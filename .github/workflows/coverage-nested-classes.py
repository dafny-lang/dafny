"""Keeps reportgenerator from counting lines of Microsoft's Cobertura reports twice.

Microsoft's reports name a nested class Outer.Inner, like a namespace, so reportgenerator counts its lines in Outer
as well (danielpalme/ReportGenerator#663). `rename REPORT...` names it Outer/Inner, as coverlet does. `check REPORT...`
fails if a report reportgenerator wrote still counts a line in more than one class.
"""

import collections
import re
import sys
import xml.etree.ElementTree as ET


def nested_name(name, classes):
    """`name` as coverlet writes a nested class. `classes` maps the names of the classes in the same assembly, without
    their type parameters, to their names. In one assembly, no namespace has the name of a class.

    >>> classes = {"Ns.Outer": "Ns.Outer", "Ns.Outer.Inner": "Ns.Outer.Inner", "Ns.G": "Ns.G<T>"}
    >>> nested_name("Ns.Outer.Inner", classes)
    'Ns.Outer/Inner'
    >>> nested_name("Ns.Outer.Inner.<>c", classes)
    'Ns.Outer/Inner.<>c'
    >>> nested_name("Ns.Outer.<>c__DisplayClass6_0<T>", classes)
    'Ns.Outer/<>c__DisplayClass6_0<T>'
    >>> nested_name("Ns.Outer.<Run>d__7<T, U>", classes)
    'Ns.Outer/<Run>d__7<T, U>'

    Microsoft puts all type parameters last, so a class nested in Ns.G<T> is Ns.G.Inner<T>:
    >>> nested_name("Ns.G.<>c<T>", classes)
    'Ns.G<T>/<>c<T>'

    A compiler-generated class may be nested in a class that has no lines of its own:
    >>> nested_name("Ns.Extensions.<AsEnumerable>d__1<T>", classes)
    'Ns.Extensions/<AsEnumerable>d__1<T>'

    Classes that are not nested keep their names:
    >>> nested_name("Ns.Outer", classes), nested_name("Ns.G<T>", classes), nested_name("Ns.Other", classes)
    ('Ns.Outer', 'Ns.G<T>', 'Ns.Other')
    """
    for i, ch in enumerate(name):
        if ch == "." and (name[:i] in classes or name.startswith("<", i + 1)):
            return classes.get(name[:i], name[:i]) + "/" + name[i + 1:]
    return name


def rename(path):
    tree = ET.parse(path)
    for package in tree.iter("package"):
        elements = list(package.iter("class"))
        classes = {re.sub(r"<[^.]*>$", "", c.get("name")): c.get("name") for c in elements}
        for c in elements:
            c.set("name", nested_name(c.get("name"), classes))
    tree.write(path, encoding="utf-8", xml_declaration=True)


def check(path):
    classes = collections.Counter(
        (c.get("filename"), line.get("number"))
        for c in ET.parse(path).iter("class")
        for line in c.iterfind("lines/line"))
    twice = [f"{file}:{line}" for (file, line), n in classes.items() if n > 1]
    if twice:
        sys.exit(f"{path} counts {len(twice)} lines in more than one class, like {twice[0]}; see {__file__}")


if __name__ == "__main__":
    command, *reports = sys.argv[1:]
    for report in reports:
        {"rename": rename, "check": check}[command](report)
