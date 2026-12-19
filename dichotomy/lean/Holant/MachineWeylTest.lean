import Holant.MachineWeylCharacters

/-!
# A polynomial test for a Pauli frame in an unordered resolution

For a fixed candidate translation and character, the transported
operator must lie in some supplied line. A product over the labels
chooses the disjunction, with one independent row index per label.
This allows arbitrary permutations and unused zero slots.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl

open Matrix Quadratic

variable {D I k : Type} [Fintype I] [Fintype D]
  {G B : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def flat (M : Matrix D D k) : D × D → k := fun x => M x.1 x.2

def translate [CommRing k] (v : B → G → k) (a : G) (b : B) :=
  Matrix.of fun y x => if y = x+a then v b x else 0

def delta [CommRing k] (P : Matrix (D × D) (D × D) k) (U : Matrix D G k) (V : Matrix G D k)
    (v : B → G → k) (a : G) (b : B) (z : D × D) :=
  let w := flat (U * translate v a b * V)
  (P *ᵥ w) z - w z

def test [CommRing k] (Q : I → Matrix (D × D) (D × D) k)
    (U : Matrix D G k) (V : Matrix G D k) (v : B → G → k) (a : G) (b : B) (t : I → D × D) :=
  ∏ i, delta (Q i) U V v a b (t i)

theorem delta_map {l : Type} [CommRing k] [CommRing l] (u : k →+* l)
    (P : Matrix (D × D) (D × D) k) (U : Matrix D G k) (V : Matrix G D k)
    (v : B → G → k) (a : G) (b : B) (z : D × D) :
    u (delta P U V v a b z) =
      delta (P.map u) (U.map u) (V.map u) (fun b x => u (v b x)) a b z := by
  simp [delta,flat,Matrix.mulVec,dotProduct,Matrix.mul_apply,translate]

variable [Field k]
  {Q : I → Matrix (D × D) (D × D) k} {U : Matrix D G k} {V : Matrix G D k}
  {v : B → G → k} {a : G} {b : B}

theorem succeeds : (∀ t, test Q U V v a b t = 0) ↔
    ∃ i, Q i *ᵥ flat (U * translate v a b * V) = flat (U * translate v a b * V) := by
  constructor
  · intro h
    by_contra! n
    have e : ∀ i, ∃ z, delta (Q i) U V v a b z ≠ 0 := by
      intro i
      by_contra! z
      exact n i (funext fun j => sub_eq_zero.mp (z j))
    choose t ht using e
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ => ht i)) (h t)
  · rintro ⟨i,hi⟩ t
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr (congrFun hi (t i)))

variable [AddCommGroup B] [DecidableEq D]

structure Coordinates (Q : I → Matrix (D × D) (D × D) k)
    (U : Matrix D G k) (V : Matrix G D k) (P : Characters G B k) : Prop where
  forward : U * V = 1
  inverse : V * U = 1
  line : ∀ a b, ∃ i, Q i *ᵥ flat (U * P.action a b * V) = flat (U * P.action a b * V)

omit [Fintype I] [Fintype G] [Fintype D] [DecidableEq D] in
theorem translate_eq (P : Characters G B k) (a : G) (b : B) :
    translate P.val a b = P.action a b := rfl

end Holant.Oracle.Chart.Weyl
