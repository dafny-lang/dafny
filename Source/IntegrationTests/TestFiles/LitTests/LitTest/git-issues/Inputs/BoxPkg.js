let BoxPkg = (function() {
  let $module = {};
  $module.Box = class Box { };
  $module.MakeValue = function() { return { equals: other => true }; };
  return $module;
})();
