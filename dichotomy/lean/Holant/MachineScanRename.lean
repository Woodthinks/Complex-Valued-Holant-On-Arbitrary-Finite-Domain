import Holant.MachineScanSchedule

/-! Renumbering incidences preserves the page tape, the priority
addresses, and every update at the two ends of a physical wire. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle.Chart.Transfer.Page
open scoped Classical

variable {X E : Type} [Fintype E] {K J I : X → Type}
  (p : Index J) (e : Index K) (r : ∀ x,I x ≃ J x) (x : X) {b d : ℕ}

theorem stateName_rename (q : J x → Page d E (K x)) :
    stateName (p.rename r) e x (q ∘ r x) = stateName p e x q := by
  unfold stateName Index.table
  congr 1
  funext j
  change name e x (q (r x ((r x).symm ((p.slot x).symm j)))) = _
  rw [Equiv.apply_symm_apply]

omit [Fintype E] in
theorem ports_rename :
    (ports (p.rename r) x).map (r x) = ports p x := by
  unfold ports
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  exact (r x).apply_symm_apply ((p.slot x).symm j)

omit [Fintype E] in
theorem labelAddresses_rename :
    (labelAddresses (p.rename r) b d x).map (Prod.map (r x) id) = labelAddresses p b d x := by
  rw [labelAddresses,labelAddresses,← ports_rename p r x,List.map_map,List.map_map]
  rfl

omit [Fintype E] in
theorem cutAddresses_rename :
    (cutAddresses (p.rename r) b d x).map (Prod.map (r x) id) = cutAddresses p b d x := by
  rw [cutAddresses,cutAddresses,← ports_rename p r x,List.map_flatMap,List.flatMap_map]
  apply congrArg (List.flatMap · _)
  funext a
  rw [List.map_map]
  rfl

def Proposal.relabel {J I E K : Type} {d : ℕ}
    (r : J ≃ I) (p : Proposal J E K d) : Proposal I E K d :=
  ⟨p.enabled,r p.atEnd,r p.opposite,p.output⟩

omit [Fintype E] in
theorem replace_rename [Field (K x)] (u v : J x) (c : Page d E (K x))
    (q : J x → Page d E (K x)) :
    replace (q ∘ r x) ((r x).symm u) ((r x).symm v) c = replace q u v c ∘ r x := by
  funext i
  change (if i = (r x).symm u then c else if i = (r x).symm v then c.dual else q (r x i)) =
    if r x i = u then c else if r x i = v then c.dual else q (r x i)
  rw [Equiv.eq_symm_apply,Equiv.eq_symm_apply]

omit [Fintype E] in
theorem priorityAdvance_rename [Field (K x)] (q : J x → Page d E (K x))
    (ls cs : List (Proposal (J x) E (K x) d)) :
    priorityAdvance (J := I) (K := K) (x := x) (q ∘ r x)
      (ls.map (Proposal.relabel (r x).symm)) (cs.map (Proposal.relabel (r x).symm)) =
      priorityAdvance (J := J) (K := K) (x := x) q ls cs ∘ r x := by
  rw [priorityAdvance,priorityAdvance,List.find?_map]
  change ((ls.find? Proposal.enabled).map (Proposal.relabel (r x).symm)).elim
      (advance (q ∘ r x) (cs.map (Proposal.relabel (r x).symm))) _ =
    ((ls.find? Proposal.enabled).elim (advance q cs) _) ∘ r x
  cases hls : ls.find? Proposal.enabled with
  | some c => exact replace_rename r x c.atEnd c.opposite c.output q
  | none =>
    simp only [Option.map_none,Option.elim_none,advance,List.find?_map]
    change ((cs.find? Proposal.enabled).map (Proposal.relabel (r x).symm)).elim (q ∘ r x) _ =
      ((cs.find? Proposal.enabled).elim q _) ∘ r x
    cases hcs : cs.find? Proposal.enabled with
    | none => rfl
    | some c => exact replace_rename r x c.atEnd c.opposite c.output q

end Holant.Oracle.Chart.Transfer.Page
