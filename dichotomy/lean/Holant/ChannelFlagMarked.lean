import Holant.ChannelFlagProgram

/-!
# Detecting a nonconstant block

One LP is solved for each choice of a marked vertex and one of its
charts. The same solution detects every possible gap at that chart.
The common moments recover an admissible global flag exhibiting it.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset
open scoped Classical

variable {K E W : Type} [Field K] {V : E → Type}
  [∀ e, AddCommGroup (V e)] [∀ e, Module K (V e)]

namespace Program

open Poly Oracle

variable (G : W → Patch K V)


abbrev Mark := Σ v : W, (G v).Chart

def pin (a : Mark G) : Allowed G := fun v b => v = a.1 → HEq b a.2

def Split (y : Tuple K V) : Prop :=
  ∃ (v : W) (j : (G v).Occ) (u w : V ((G v).edge j)), u ≠ 0 ∧ w ≠ 0 ∧
    (y ((G v).edge j)).ht u < (y ((G v).edge j)).ht w

def Witness (a : Mark G) (x : Column G → ℝ) : Prop :=
  ∃ (j : (G a.1).Occ) (i k : (G a.1).Idx j), i ≤ k ∧
    x (wt G a.1 a.2 j i) < x (wt G a.1 a.2 j k)

variable [∀ e, Finite (V e)] [∀ e, FiniteDimensional K (V e)]
  [Fintype (Column G)] {G} {x : Column G → ℝ} {a : Mark G}

theorem witness_recover (h : Feasible (matrix G (pin G a)) x) (hw : Witness G a x) :
    admissible G (recovered G x) ∧ Split G (recovered G x) := by
  obtain ⟨j,i,k,hik,hgap⟩ := hw
  obtain ⟨d,g⟩ := matrix_iff.mp h a.1
  have hp : 0 < x (mass G a.1 a.2) := by
    have h₁ := ((d.localTest a.2).bound j i).1
    have h₂ := ((d.localTest a.2).bound j k).2
    linarith
  have hs : 0 < x (scale G) := by
    rw [← d.total]
    exact hp.trans_le (single_le_sum (f := fun b => x (mass G a.1 b))
      (fun b _ => (d.localTest b).pos) (mem_univ _))
  refine ⟨recover h hs,a.1,j,a.2 j i,a.2 j k,(a.2 j).ne_zero _,(a.2 j).ne_zero _,?_⟩
  refine d.gap hs j (a.2 j) i k ?_ hik ⟨a.2,hgap⟩
  intro b hb
  exact congrFun (eq_of_heq (g b hb rfl)) j

theorem witness_complete {y : Tuple K V} (hy : admissible G y) (hs : Split G y) :
    ∃ a : Mark G, ∀ x, Maximal (matrix G (pin G a)) x → Witness G a x := by
  obtain ⟨v,j,u,w,hu,hw,lt⟩ := hs
  choose c hc using (fun e => sorted_exists (y e))
  let b : ∀ v, (G v).Chart := fun v j => c ((G v).edge j)
  let a : Mark G := ⟨v,b v⟩
  have hd : ∀ v j, Sorted (y ((G v).edge j)) (b v j) := fun v j => hc _
  obtain ⟨i,_,hi⟩ := (hd v j).1.attains hu
  obtain ⟨k,_,hk⟩ := (hd v j).1.attains hw
  rw [hi,hk] at lt
  have hik : i ≤ k := le_of_not_gt (fun h => lt.not_ge ((hd v j).2 h.le))
  have hf : Feasible (matrix G (pin G a)) (encode G y b) := by
    refine feasible_encode hy hd ?_
    intro l h
    change l = v at h
    subst l
    rfl
  refine ⟨a,fun x hx => ⟨j,i,k,hik,?_⟩⟩
  apply (gap_iff (A := pin G a) v (b v) j hik).mp
  apply hx.2 _ hf
  apply (gap_iff v (b v) j hik).mpr
  change (G v).weights y (b v) (b v) j i < (G v).weights y (b v) (b v) j k
  simpa only [Patch.weights,ite_true] using lt

theorem decision (family : Mark G → Column G → ℝ)
    (optimal : ∀ a, Maximal (matrix G (pin G a)) (family a)) :
    (∃ y, admissible G y ∧ Split G y) ↔ ∃ a, Witness G a (family a) := by
  constructor
  · rintro ⟨y,hy,hs⟩
    obtain ⟨a,ha⟩ := witness_complete hy hs
    exact ⟨a,ha _ (optimal a)⟩
  · rintro ⟨a,ha⟩
    exact ⟨_,witness_recover (optimal a).1 ha⟩


end Program

end Holant.Channel.Filtration