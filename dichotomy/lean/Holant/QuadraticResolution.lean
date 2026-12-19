import Holant.QuadraticFourier

/-!
# Complete Pauli resolutions on edges

The two orientations of a matrix coordinate use inverse transpose choices.
Summing the common line variable enforces equality of both the ket indices
and the dual indices. The statement for many edges permits distinct groups,
dimensions and choices of coordinates on different edges.
-/

set_option autoImplicit false

namespace Holant.Quadratic

variable {G B K : Type} [Field K]

/-- The two components of a state are its dual and ket indices. -/
structure Resolution (G L K : Type) [DecidableEq G] [Fintype L] [Field K] where
  line : L → Bool → G × G → K
  scale : K
  complete : ∀ z : Bool → G × G, (∑ s, ∏ t, line s t (z t)) =
    if z false = z true then scale else 0

namespace Characters

variable [AddCommGroup G] [AddCommGroup B] [DecidableEq G] (P : Characters G B K)

/-- Matrix entry of a translation and modulation. The opposite orientation
uses the same translation and the inverse character. -/
def line (s : G × B) (t : Bool) (z : G × G) : K :=
  if z.1 = z.2 + s.1 then P.val s.2 (if t then -z.2 else z.2) else 0

variable [Fintype G] [Fintype B]

theorem resolution_eq (z : Bool → G × G) :
    (∑ s, ∏ t, P.line s t (z t)) = if z false = z true then (Fintype.card B : K) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.prod_bool,line,Bool.false_eq_true,↓reduceIte]
  let a := (z false).1 - (z false).2
  have ha : (z false).1 = (z false).2 + a := (add_sub_cancel _ _).symm
  rw [Finset.sum_eq_single a]
  · by_cases hu : (z true).1 = (z true).2 + a
    · simp only [ha,hu,↓reduceIte,← P.add]
      by_cases hm : (z false).2 = (z true).2
      · have hz : z false = z true := Prod.ext (by rw [ha,hu,hm]) hm
        simp [hz]
      · have hz : z false ≠ z true := fun h => hm (congrArg Prod.snd h)
        have hn : -(z true).2 + (z false).2 ≠ 0 := by
          rw [add_comm,← sub_eq_add_neg]
          exact sub_ne_zero.mpr hm
        rw [P.orthogonal hn]
        simp only [hz,↓reduceIte]
    · have hz : z false ≠ z true :=
        fun h => hu (by rw [← h]; exact ha)
      simp only [hu,hz,↓reduceIte,zero_mul,Finset.sum_const_zero]
  · intro c _ hc
    have hn : (z false).1 ≠ (z false).2 + c := by
      intro he
      exact hc (add_left_cancel (he.symm.trans ha))
    simp only [hn,↓reduceIte,mul_zero,Finset.sum_const_zero]
  · exact fun hn => (hn (Finset.mem_univ a)).elim

def resolution : Resolution G (G × B) K where
  line := P.line
  scale := Fintype.card B
  complete := P.resolution_eq

end Characters

namespace Resolution

variable {E : Type} [Fintype E] [DecidableEq E] {D L : E → Type}
  [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)] [∀ e, Fintype (L e)]

abbrev Ends (D : E → Type) := ∀ e, Bool → D e × D e

def diag (u : (∀ e, D e) × (∀ e, D e)) : Ends D := fun e _ => (u.1 e,u.2 e)

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)] in
theorem diag_injective : Function.Injective (diag (D := D)) := by
  intro x y h
  exact Prod.ext (funext fun e => congrArg Prod.fst (congrFun (congrFun h e) false))
    (funext fun e => congrArg Prod.snd (congrFun (congrFun h e) false))

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)] in
theorem diag_range (z : Ends D) : z ∈ Set.range diag ↔ ∀ e, z e false = z e true := by
  constructor
  · rintro ⟨u,rfl⟩ e
    rfl
  · intro h
    refine ⟨(fun e => (z e false).1,fun e => (z e false).2),?_⟩
    funext e t
    cases t
    · rfl
    · exact h e

variable (P : ∀ e, Resolution (D e) (L e) K)

def kernel (z : Ends D) (s : ∀ e, L e) := ∏ e, ∏ t, (P e).line (s e) t (z e t)

omit [∀ e, Fintype (D e)] in
theorem kernel_sum (z : Ends D) : (∑ s, kernel P z s) =
    if ∀ e, z e false = z e true then ∏ e, (P e).scale else 0 := by
  unfold kernel
  rw [← Fintype.prod_sum (κ := L) (fun e s => ∏ t, (P e).line s t (z e t))]
  simp only [Resolution.complete,Finset.prod_ite_zero,Finset.mem_univ,true_implies]

def doubled (f : Ends D → K) (s : ∀ e, L e) := ∑ z, f z * kernel P z s

/-- Resolution before the local factors are grouped into vertices. -/
theorem contract (f : Ends D → K) :
    (∑ s, doubled P f s) = (∑ u, f (diag u)) * ∏ e, (P e).scale := by
  unfold doubled
  rw [Finset.sum_comm,Finset.sum_mul]
  simp only [← Finset.mul_sum,kernel_sum]
  symm
  refine Fintype.sum_of_injective diag diag_injective _ _ ?_ ?_
  · intro z hz
    have hn := mt (diag_range z).mpr hz
    simp only [hn,↓reduceIte,mul_zero]
  · intro u
    simp only [diag,implies_true,↓reduceIte]

end Resolution

end Holant.Quadratic

