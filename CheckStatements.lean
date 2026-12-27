import Audit
import Lean

open Lean in
run_cmd do
  for thm in [`orderQuarterObstruction, `q742b, `q742c, `nrs33] do
    let decl ← getConstInfo thm
    let cs := decl.type.getUsedConstants
    for name in cs do
      let some mod ← findModuleOf? name | throwError "Cannot determine source of {name}"
      if (`Audit).isPrefixOf mod then
        throwError "Project constant {name} from {mod} in the statement of {thm}"
    logInfo m!"{thm} has {cs.size} distinct constants in its type, zero from the project."
