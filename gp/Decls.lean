import Lean
import Pvm
open Lean Meta

def bad (s : String) : Bool :=
  ["rec", "recOn", "casesOn", "below", "brecOn", "binductionOn", "noConfusion", "noConfusionType",
   "ctorIdx", "toCtorIdx", "injEq", "inj", "sizeOf_spec", "eq_def", "ofNat", "ctorElim",
   "ctorElimType", "induct", "mutual_induct", "fun_cases", "elim"].contains s ||
  s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_" || s.startsWith "_" ||
  s.startsWith "spec_" || s.startsWith "fix_" ||
  match s.toList with | 'i' :: 'n' :: 's' :: 't' :: c :: _ => c.isUpper | _ => false

#eval show MetaM Unit from do
  let e ← getEnv
  let ms := e.header.moduleNames
  let mut o : Array String := #[]
  for (n, i) in e.const2ModIdx.toList do
    let m := ms[i.toNat]!
    unless (`Pvm).isPrefixOf m do continue
    if n.isInternalDetail || n.components.any (fun c => bad c.toString) then continue
    let some r ← findDeclarationRanges? n | continue
    let k := match e.find? n with
      | some (.defnInfo _) => "def" | some (.thmInfo _) => "thm" | some (.inductInfo _) => "ind"
      | some (.ctorInfo _) => "ctor" | some (.opaqueInfo _) => "opaque" | some (.axiomInfo _) => "ax"
      | _ => "other"
    let d := ((← findDocString? e n).getD "").replace "\n" " " |>.replace "\t" " "
    o := o.push s!"{n}\t{m}\t{r.range.pos.line}\t{r.range.endPos.line}\t{k}\t{d}"
  IO.println ("\n".intercalate (o.qsort (· < ·)).toList)
