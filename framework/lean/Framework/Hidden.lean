import Framework.SignTable
import Mathlib.Algebra.Group.TransferInstance
import Framework.WeightedWitness

/-! One four-ary label on either side suffices to hide the complexity branch from the whole binary table. The state type can be any nontrivial finite set. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
namespace Holant.Framework.Signs
open Structure BinaryFactors

variable (D : Type) [DecidableEq D]

def equality4 (x : Fin 4 → D) : ℂ := if ∀ i j, x i=x j then 1 else 0
def interaction (x : Fin 4 → D) : ℂ := Bouquet.weighted (Bouquet.H id) (x ∘ Directed.order.symm)

theorem positive_entry (x : Fin 4 → D) :
    interaction D x = if x 0=x 1 ∧ x 2=x 3 then Bouquet.H id (x 0) (x 2) else 0 := rfl

def exampleAt (b : Bool) : Alphabet D where
  count := 1
  arity _ := 4
  entry _ := if b then interaction D else equality4 D
  algebraic i x := by
    change IsAlgebraic ℚ ((if b then interaction D else equality4 D) x)
    cases b
    · simp only [Bool.false_eq_true,ite_false,equality4]
      split
      · exact isAlgebraic_one
      exact isAlgebraic_zero
    · simp only [ite_true,positive_entry]
      split
      · exact isAlgebraic_natCast _
      exact isAlgebraic_zero

theorem fixed (b : Bool) (i) : Fixed ((exampleAt D b).entry i) := by
  have t (x : Fin 4 → D) (s : x 0=x 1 ∧ x 2=x 3) (p : D → BinaryCode.K) :
      ∑ j, p (x j)=0 := by
    rw [Fin.sum_univ_four,s.1,s.2,CharTwo.add_self_eq_zero,zero_add,CharTwo.add_self_eq_zero]
  cases b
  · change Fixed (equality4 D)
    constructor
    · intro x n p
      simp [equality4] at n
      exact t x ⟨n _ _,n _ _⟩ p
    intro σ x
    simp [equality4,σ.injective.eq_iff]
  change Fixed (interaction D)
  constructor
  · intro x n
    exact t x (by_contra fun k => n ((positive_entry _ x).trans (ite_eq_right k)))
  intro σ x
  simp [positive_entry,Bouquet.H,Bouquet.h,σ.injective.eq_iff]

theorem flat [AddGroup D] (i) : Translate.Flat ((exampleAt D false).entry i) := by
  change Translate.Flat (equality4 D)
  intro x y p q z
  simp [equality4] at p q
  have t : (∀ i j, (y-x+z) i=(y-x+z) j) ↔ ∀ i j, z i=z j := by
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    simp only [Pi.sub_apply,Pi.add_apply,p i j,q i j,add_right_inj]
  simp only [equality4,t]

variable [Fintype D] [Nontrivial D]

omit [Fintype D] in
theorem connected : Indecomposable (equality4 D) := by
  obtain ⟨i,j,n⟩ := exists_pair_ne D
  let a := fun _ : Fin 4 => i
  let b := fun _ : Fin 4 => j
  have u : equality4 D a=1 := by simp [a,equality4]
  have v : equality4 D b=1 := by simp [b,equality4]
  refine ⟨fun t => one_ne_zero (u.symm.trans (congrFun t a)),fun s l r k => ?_⟩
  obtain ⟨x,p⟩ := Finset.card_pos.mp l
  obtain ⟨y,_,q⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (Finset.univ : Finset (Fin 4)).card by simpa using r)
  have m : equality4 D (mix s a b)=0 := by
    apply ite_eq_right
    intro e
    have w := e x y
    simp [mix,a,b,p,q,n] at w
  have h := (splits_iff_minors _ _).mp k a b
  simp [u,v,m] at h

theorem has_copy : HasQ (exampleAt D false) := by
  let G := singleDiagram (exampleAt D false) (0:Fin 1) (Equiv.refl _)
  have t : G.eval=equality4 D :=
    funext fun x => singleDiagram_eval _ _ _ x
  exact ⟨G,t.symm ▸ connected D⟩

theorem fails : ¬Directed.Passes (exampleAt D true) := by
  obtain ⟨a,b,p⟩ := exists_pair_ne D
  intro e
  let G := singleDiagram (exampleAt D true) (0:Fin 1) Directed.order
  have t : G.eval=Bouquet.weighted (Bouquet.H id) := by
    funext x
    rw [show G.eval x=interaction D (x ∘ Directed.order) from singleDiagram_eval _ _ _ x,
      interaction,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  exact Bouquet.fails id (i := a) (b := b) p (t ▸ e G)

theorem hidden (b : Bool) :
    ClassifiedAt (exampleAt D b) (.F0,.Q) (some 4) ∧
    Table (exampleAt D b)={scalarOrbit 0,scalarOrbit 1} ∧
    (Directed.Passes (exampleAt D b) ↔ b=false) := by
  have q : HasQ (exampleAt D b) := by
    cases b
    · exact has_copy D
    exact BinaryFactors.failure_column (fails D)
  refine ⟨⟨⟨row _ (fixed D b),q⟩,(four_iff _).mpr (witness_four_of_Q _ q)⟩,
    table _ (fixed D b),?_⟩
  let _ := (Fintype.equivFin D).addGroup
  cases b
  · exact ⟨fun _ => rfl,fun _ => condition _ (fixed D _) (flat D)⟩
  · exact ⟨fun h => (fails D h).elim,fun e => (Bool.false_ne_true e.symm).elim⟩

end Holant.Framework.Signs
