// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

datatype MultisetContainer = EmptySet | BooleanMultiset(containerSet: multiset<bool>)

method Main() {
    var initialMultiset := multiset{false};
    
    for iteration := 0 to 31 {
        var multisetInstance := BooleanMultiset(initialMultiset); 
        initialMultiset := initialMultiset + multisetInstance.containerSet;  
    }
    print initialMultiset > initialMultiset;
}
