import Holant.MachineScanSchedule
import Holant.ClassicalScanRun

/-! The numerical address lists choose exactly the first strict geometric
probe for the same ordinals and fixed mask numbering. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Oracle.Chart.Transfer.Page
open scoped Classical

variable {X : Type} {J : X → Type} (p : Index J) {b d : ℕ} (x : X)

def queryPriority (p : Index J) (x : X) (a : J x × Option (CutAddress b d)) : ℕ :=
  match a.2 with
  | none => (p.slot x a.1).val
  | some c => p.length x + (p.slot x a.1).val * Fintype.card (CutAddress b d) +
      (Fintype.equivFin (CutAddress b d) c).val

theorem queryPriority_earlier (i j : J x) (c : CutAddress b d) :
    queryPriority (b := b) (d := d) p x (i,none) < queryPriority p x (j,some c) := by
  have hi := (p.slot x i).isLt
  change (p.slot x i).val < p.length x + _ + _
  omega

theorem label_addresses_pairwise :
    (labelAddresses p b d x).Pairwise (fun a c => queryPriority p x a < queryPriority p x c) := by
  rw [labelAddresses,List.pairwise_map,ports,List.pairwise_ofFn]
  intro i j h
  simp only [queryPriority,Equiv.apply_symm_apply]
  exact h

theorem cut_addresses_pairwise :
    (cutAddresses p b d x).Pairwise (fun a c => queryPriority p x a < queryPriority p x c) := by
  change ((List.ofFn (p.slot x).symm).flatMap (fun i =>
    (List.ofFn (Fintype.equivFin (CutAddress b d)).symm).map (fun k => (i,some k)))).Pairwise _
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map,List.pairwise_ofFn]
    intro u w hu
    simp only [queryPriority,Equiv.apply_symm_apply,add_lt_add_iff_left]
    exact hu
  · rw [List.pairwise_ofFn]
    intro i j hij a ha c hc
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hc
    simp only [queryPriority,Equiv.apply_symm_apply]
    have h : i.val < j.val := hij
    have e := (Fintype.equivFin (CutAddress b d) a).isLt
    have hh := Nat.mul_le_mul_right (Fintype.card (CutAddress b d)) h
    rw [Nat.succ_mul] at hh
    omega

theorem first_of_find {A : Type} {l : List A} {key : A → ℕ} {test : A → Bool} {a : A}
    (order : l.Pairwise (fun u w => key u < key w)) (found : l.find? test = some a) :
    test a = true ∧ ∀ w ∈ l, test w = true → key a ≤ key w := by
  induction l with
  | nil => simp at found
  | cons c l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    by_cases hc : test c = true
    · simp [List.find?,hc] at found
      subst c
      exact ⟨hc,fun w hw _ => (List.mem_cons.mp hw).elim (fun he => he ▸ le_rfl)
        (fun ht => (head w ht).le)⟩
    · have hfalse : test c = false := Bool.eq_false_of_not_eq_true hc
      simp [List.find?,hfalse] at found
      obtain ⟨ha,h⟩ := ih tail found
      exact ⟨ha,fun w hw ht => (List.mem_cons.mp hw).elim (fun he => (hc (he ▸ ht)).elim)
        (fun hw' => h w hw' ht)⟩

end Holant.Oracle.Chart.Transfer.Page

namespace Holant.Pauli.Sites.Scan
open Cook.Directed Change Oracle.Chart.Transfer

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Fintype V]
  {G : Bundle C} {S : Set (Gate G D)} {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)] {N : Sites S I B}
  {X : Type} {J : X → Type} {x : X} (p : Oracle.Index J) (number : (Σ v, I v) ≃ J x) {b d : ℕ}

def Layout.ofOrdinals (port : ∀ v, I v ↪ Fin b) (size : ∀ a, Fintype.card (B a) ≤ d) :
    Layout N b d where
  port := port
  size := size
  priority a := Page.queryPriority p x (number a.1,a.2)
  earlier a c k := Page.queryPriority_earlier p x (number a) (number c) k

variable {port : ∀ v, I v ↪ Fin b} {size : ∀ a, Fintype.card (B a) ≤ d}

omit [Fintype V] in
theorem first_label_of_find {test : (Σ v, I v) → Prop} [DecidablePred test] {a : Σ v, I v}
    (found : (Page.labelAddresses p b d x).find? (fun q => decide (test (number.symm q.1))) =
      some (number a,none)) :
    First (fun a => (Layout.ofOrdinals (N := N) p number port size).priority (a,none)) test a := by
  obtain ⟨ha,first⟩ := Page.first_of_find (Page.label_addresses_pairwise (b := b) (d := d) p x) found
  refine ⟨of_decide_eq_true (by simpa only [Equiv.symm_apply_apply] using ha),fun c hc => ?_⟩
  exact first (number c,none) (Page.all_label_addresses p b d x (number c))
    (by simp [hc])

omit [Fintype V] in
theorem first_cut_of_find {test : Query I b d → Prop} [DecidablePred test]
    (cutOnly : ∀ a, ¬ test (a,none)) {a : Σ v, I v} {k : Page.CutAddress b d}
    (found : (Page.cutAddresses p b d x).find? (fun q => decide (test (number.symm q.1,q.2))) =
      some (number a,some k)) : First (Layout.ofOrdinals (N := N) p number port size).priority test (a,some k) := by
  obtain ⟨ha,first⟩ := Page.first_of_find (Page.cut_addresses_pairwise (b := b) (d := d) p x) found
  refine ⟨of_decide_eq_true (by simpa only [Equiv.symm_apply_apply] using ha),?_⟩
  rintro ⟨c,_|z⟩ hc
  · exact (cutOnly c hc).elim
  exact first (number c,some z) (Page.all_cut_addresses p b d x (number c) z) (by simp [hc])

end Holant.Pauli.Sites.Scan
