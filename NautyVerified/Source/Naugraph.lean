import NautyVerified.Source.Unit

namespace NautyVerified.Source

-- Lake does not track the JSON that `c_unit` reads; this hash, updated whenever
-- the unit is regenerated, makes the module (and its dependents) rebuild.
-- c/csyntax/naugraph.json sha256: 736f2bb49e10bec85b463b88c7db695cdd1d6618024c50c241ccaaf3e7eebba6
c_unit naugraph from "c/csyntax/naugraph.json"

end NautyVerified.Source
