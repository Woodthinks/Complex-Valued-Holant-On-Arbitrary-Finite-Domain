import Holant.MachineFieldExtension
import Holant.MachineFrobenius
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Bounded phase lifting in finite fields

One common extension of degree divisible by m! contains every root
of each nonconstant polynomial of degree at most m over the base.
The machine can extract a powered local scalar even when the desired
power depends on the instance.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Extension

open Polynomial
variable {K L : Type} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
variable {m n : ℕ}

theorem powers (d : m.factorial ∣ Module.finrank K L) (h : 0 < n) (b : n ≤ m) (a : K) :
    ∃ z : L, z ^ n = algebraMap K L a := by
  let Ω := AlgebraicClosure K
  let ι : L →ₐ[K] Ω := IsAlgClosed.lift
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω a) h
  obtain ⟨z,hz⟩ := roots ι.toRingHom d (X ^ n - C a) (X_pow_sub_C_ne_zero h a)
    (by rw [natDegree_X_pow_sub_C]; exact b) (z := u) (by simp [hu])
  refine ⟨z,ι.injective ?_⟩
  rw [map_pow,hz,hu]
  exact (ι.commutes a).symm

section Algorithm
variable {X : Type} {enc : X → Word} {K L : X → Type}
variable [∀ x, Field (K x)] [∀ x, Fintype (K x)] [∀ x, Field (L x)] [∀ x, Fintype (L x)]
variable [∀ x, Algebra (K x) (L x)] {e : Index K} {f : Index L}

theorem Indexed.extract (g : Indexed enc e f) {n : X → ℕ} {a : ∀ x, K x}
    (d : ∀ x, m.factorial ∣ Module.finrank (K x) (L x)) (h : ∀ x, 0 < n x)
    (b : ∀ x, n x ≤ m) (hn : Counts enc n) (ha : e.Item false (fun _ => True) enc a) :
    ∃ z : ∀ x, L x, f.Item false (fun _ => True) enc z ∧
      ∀ x, z x ^ n x = algebraMap (K x) (L x) (a x) := by
  apply f.witness _ g.field.clock _ (fun x => powers (d x) (h x) (b x) (a x))
  have c := f.origin (ε := false) (ok := fun _ => True) (enc := enc)
  exact ((g.field.read Sigma.fst c).pow f.element (hn.read _ c)).eq
    (g.embed Sigma.fst _ c (ha.read _ c))

end Algorithm
end Holant.Oracle.Extension
