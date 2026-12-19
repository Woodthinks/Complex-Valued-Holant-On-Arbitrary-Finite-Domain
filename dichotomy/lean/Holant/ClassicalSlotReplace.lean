import Holant.ClassicalSlotAxis
import Holant.ClassicalEmbedded

/-!
# Coordinate update in a split

The new first two positions are the two children. All other
positions keep their old basis and exchange operator. The first
child exchange equals the physical exchange from the matched cut.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

open Change

variable {X I A B C : Type} [Fintype X] [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Fintype X] in
theorem change (U : Matrix X A ℂ) (e : B ≃ A)
    (p : Equiv.Perm (A × A)) (q : Equiv.Perm (B × B))
    (he : ∀ x, (e.prodCongr e) (q x) = p ((e.prodCongr e) x)) :
    expand (U.submatrix id e ⊗ₖ U.submatrix id e) (flipGate q) =
    expand (U ⊗ₖ U) (flipGate p) := by
  let l := e.prodCongr e
  have hq : flipGate q = (flipGate p).submatrix l l := by
    ext x y
    simp only [Matrix.submatrix_apply,flipGate,Matrix.of_apply,l,← he,
      (e.prodCongr e).injective.eq_iff]
  have hh : U.submatrix id e ⊗ₖ U.submatrix id e = (U ⊗ₖ U).submatrix id l := rfl
  rw [hq,hh,expand,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,expand]

abbrev added (i : I) := Option (Option ({i}ᶜ : Finset I))

def children (T : I → Type) (i : I) (A B : Type) : added i → Type
  | none => A
  | some none => B
  | some (some j) => T j.1

instance finiteChildren (i : I) : ∀ j, Fintype (children T i A B j)
  | none => inferInstanceAs (Fintype A)
  | some none => inferInstanceAs (Fintype B)
  | some (some j) => inferInstanceAs (Fintype (T j.1))

instance equalChildren (i : I) : ∀ j, DecidableEq (children T i A B j)
  | none => inferInstanceAs (DecidableEq A)
  | some none => inferInstanceAs (DecidableEq B)
  | some (some j) => inferInstanceAs (DecidableEq (T j.1))

instance liveChildren [Nonempty A] [Nonempty B] (i : I) :
    ∀ j, Nonempty (children T i A B j)
  | none => inferInstanceAs (Nonempty A)
  | some none => inferInstanceAs (Nonempty B)
  | some (some j) => inferInstanceAs (Nonempty (T j.1))

def group (T : I → Type) (i : I) (A B : Type) :
    Config (children T i A B) ≃ (A × B) × rest T i where
  toFun x := ((x none,x (some none)),fun j => x (some (some j)))
  invFun p
    | none => p.1.1
    | some none => p.1.2
    | some (some j) => p.2 j
  left_inv x := by
    funext i
    rcases i with _|(_|i) <;> rfl
  right_inv p := rfl

variable (V : Matrix X (Config T) ℂ) (i : I) (Z : Matrix (T i) (A × B) ℂ)

def extra := Z ⊗ₖ (1 : Op (rest T i))

def replace : Matrix X (Config (children T i A B)) ℂ :=
  (chart V i * extra i Z).submatrix id (group T i A B)

omit [Fintype X] [DecidableEq A] [DecidableEq B] in
theorem support (hz : Z * Zᴴ = 1) :
    replace V i Z * (replace V i Z)ᴴ = V * Vᴴ := by
  have ht : extra i Z * (extra i Z)ᴴ = 1 := by
    rw [extra,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hz,
      Matrix.conjTranspose_one,Matrix.mul_one,Matrix.one_kronecker_one]
  rw [replace,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (extra i Z),ht,Matrix.one_mul,chart_support]

omit [Fintype A] [Fintype B] in
theorem isometry (hv : Vᴴ * V = 1) (hz : Zᴴ * Z = 1) :
    (replace V i Z)ᴴ * replace V i Z = 1 := by
  have ht : (extra i Z)ᴴ * extra i Z = 1 := by
    rw [extra,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hz,
      Matrix.conjTranspose_one,Matrix.mul_one,Matrix.one_kronecker_one]
  rw [replace,Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (chart V i)ᴴ,
    chart_iso hv,Matrix.one_mul,ht,Matrix.submatrix_one_equiv]

def leading (A B C : Type) : Equiv.Perm (((A × B) × C) × ((A × B) × C)) where
  toFun p := (((p.2.1.1,p.1.1.2),p.1.2),((p.1.1.1,p.2.1.2),p.2.2))
  invFun p := (((p.2.1.1,p.1.1.2),p.1.2),((p.1.1.1,p.2.1.2),p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype B] [Fintype C] in
theorem leading_sum :
    (∑ a : A, ∑ d : A, ((Matrix.single a d 1 ⊗ₖ (1 : Op B)) ⊗ₖ (1 : Op C)) ⊗ₖ
      ((Matrix.single d a 1 ⊗ₖ (1 : Op B)) ⊗ₖ (1 : Op C))) = flipGate (leading A B C) := by
  ext ⟨⟨⟨a,b⟩,x⟩,⟨⟨c,d⟩,y⟩⟩ ⟨⟨⟨i,j⟩,z⟩,⟨⟨k,l⟩,w⟩⟩
  rw [Matrix.sum_apply,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [Matrix.sum_apply,Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
    · simp [flipGate,leading,Matrix.single_apply,Matrix.one_apply,mul_ite,← ite_and,and_assoc,
        and_comm,and_left_comm]
    intro p _ hp
    simp [Matrix.single_apply,hp]
  intro p _ hp
  simp [Matrix.sum_apply,Matrix.single_apply,hp]

omit [Fintype X] [DecidableEq A] in
theorem nested (D : Op A) :
    expand (chart V i * extra i Z) ((D ⊗ₖ (1 : Op B)) ⊗ₖ (1 : Op (rest T i))) =
    action (chart V i) (action Z D) := by
  have ht : expand (1 : Op (rest T i)) (1 : Op (rest T i)) = 1 := by
    rw [expand,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.one_mul]
  rw [← expand_comp,extra,expand_pair,ht]
  rfl

omit [Fintype X] in
theorem first :
    exchange (replace V i Z) {none} =
    ∑ a : A, ∑ d : A, action (chart V i) (action Z (Matrix.single a d 1)) ⊗ₖ
      action (chart V i) (action Z (Matrix.single d a 1)) := by
  have h : ∀ x, ((group T i A B).prodCongr (group T i A B))
      (swap (children T i A B) {none} x) =
      leading A B (rest T i) (((group T i A B).prodCongr (group T i A B)) x) := by
    intro x
    simp [group,swap,leading,Prod.map]
  rw [exchange,replace,change _ _ _ _ h,← leading_sum]
  simp only [expand_sum,expand_pair,nested]

end Slot

end Holant.Pauli

