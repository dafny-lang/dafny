// The Directory.Packages.props here enables central package management; the CHECK fails if restore ran without it.
// RUN: %build --target cs "%s" --output "%t/A"
// RUN: %OutputCheck --file-to-check "%t/obj/A/project.assets.json" "%s"
// CHECK: "centralPackageVersionsManagementEnabled": true

method Main() {
}
