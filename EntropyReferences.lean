import A43.Entropy.Main
import A43.Entropy.FixedTest

/- Every Lean name cited in StripEntropy.tex is a theorem of A43.Entropy or A43. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let paper ← IO.FS.readFile "StripEntropy.tex"
  let mut cites := 0
  let mut seen : NameSet := {}
  for rest in (paper.splitOn "\\lean{").drop 1 do
    let name := ((rest.splitOn "}").headD "").toName
    let some full := [`A43.Entropy ++ name, `A43 ++ name].find? fun n =>
        match env.find? n with
        | some (.thmInfo _) => true
        | _ => false
      | throwError "No theorem for the reference {name}"
    cites := cites + 1
    seen := seen.insert full
  if cites == 0 then throwError "No Lean references found"
  logInfo m!"All {cites} references in StripEntropy.tex point to theorems ({seen.size} distinct)."
