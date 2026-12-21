import Framework.CountingCopies

/-! Residues of closed nonzero graphs form an additive subgroup. A fixed graph with the opposite residue is available for every attainable residue. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Powers


variable {D : Type} (F : Alphabet D) (m : Fin F.count → ℕ)

abbrev Residue (F : Alphabet D) (m : Fin F.count → ℕ) := (i : Fin F.count) → ZMod (m i)

def residue (G : Instance F) : Residue F m := fun i => count G.graph.label (some i)

def empty (F : Alphabet D) : Instance F :=
  ⟨0,0,⟨Fin.elim0,Equiv.equivOfIsEmpty _ _⟩⟩

theorem zero : residue F m (empty F)=0 := by
  funext i
  simp [empty,residue,counts]

theorem sum (G H : Instance F) : residue F m (unite G H)=residue F m G+residue F m H := by
  funext i
  simp only [residue,unite_count,Nat.cast_add,Pi.add_apply]

theorem zero_iff (G : Instance F) :
    residue F m G=0 ↔ ∀ i, mult F m i ∣ count G.graph.label i := by
  constructor
  · intro h i
    cases i with
    | none => exact one_dvd _
    | some i => exact (ZMod.natCast_eq_zero_iff _ _).mp (congrFun h i)
  intro k
  funext i
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (k (some i))

variable [Fintype D] [DecidableEq D]

theorem empty_value : Holant.partition (empty F)=1 := by
  unfold Holant.partition Diagram.eval Wiring.eval Wiring.term
  let _ : IsEmpty (Fin (empty F).vertices) := inferInstanceAs (IsEmpty (Fin 0))
  let _ : IsEmpty (Fin (empty F).edges) := inferInstanceAs (IsEmpty (Fin 0))
  rw [Fintype.sum_unique,Fintype.prod_empty]

def support : AddSubmonoid (Residue F m) where
  carrier := {s | ∃ G : Instance F, residue F m G=s ∧ Holant.partition G≠0}
  zero_mem' := ⟨empty F,zero F m,by rw [empty_value];exact one_ne_zero⟩
  add_mem' := by
    rintro _ _ ⟨G,rfl,g⟩ ⟨H,rfl,h⟩
    exact ⟨unite G H,sum F m G H,by rw [unite_value];exact mul_ne_zero g h⟩

omit [Fintype D] [DecidableEq D] in
theorem finite (p : ∀ i, 0<m i) : Finite (Residue F m) := by
  let _ (i) : NeZero (m i) := ⟨(p i).ne'⟩
  exact inferInstanceAs (Finite ((i : Fin F.count) → ZMod (m i)))

def group (p : ∀ i, 0<m i) : AddSubgroup (Residue F m) where
  __ := support F m
  neg_mem' := by
    let _ := finite F m p
    intro x h
    have k := addOrderOf_pos x
    have t := addOrderOf_nsmul_eq_zero x
    obtain ⟨n,g⟩ := Nat.exists_eq_succ_of_ne_zero k.ne'
    rw [g,succ_nsmul] at t
    rw [← eq_neg_of_add_eq_zero_left t]
    exact (support F m).nsmul_mem h n

end Holant.Framework.Powers
