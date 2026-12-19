import Holant.ListedRatSum

/-! Signed coordinates and exact sums over a subset. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book
namespace Poly.Given
variable (s : LP.Solver)
variable {X : Type} {enc : X → Word} {U V : X → Type}
  [∀ x, Fintype (U x)] [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
  {a : ∀ x, Book (U x)} {b : ∀ x, Book (V x)} {m : ∀ x, V x → Row (U x)}
  (h : Given enc a b m)
include h


theorem rational {i : ∀ x, Columns (U x) (V x)}
    (hi : Read enc (fun x => columns (a x) (b x)) i) :
    RatBits enc (fun x => cubePoint s (a x) (b x) (m x) ((columns (a x) (b x)).order (i x))) := by
  obtain ⟨n,d⟩ := h.coordinate s hi
  apply RatBits.parts _ d
  refine n.signed.cong fun x => Int.toNat_of_nonneg ?_
  exact Rat.num_nonneg.mpr ((s.feasible (cubePoint_eq s (a x) (b x) (m x))).2 _).1

theorem optimal {i : ∀ x, U x} (hi : Read enc a i) :
    RatBits enc (fun x => optimalPoint s (a x) (b x) (m x) (i x)) :=
  (h.rational s (inl hi (fun x => union (a x) (b x)))).sub
    (h.rational s (inr a (inl hi b)))

end Poly.Given
end Holant.Channel.Filtration
