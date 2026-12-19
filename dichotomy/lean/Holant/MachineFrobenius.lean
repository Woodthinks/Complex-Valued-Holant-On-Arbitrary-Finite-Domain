import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Data.Finite.Perm

/-!
# Finite orbits and simultaneous descent

Over a field of order q, any collection of at most m entries which
Frobenius permutes lies in a common extension of degree m!. The same
bound works for all such collections, independently of their number.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Extension
open Polynomial

variable {I J K L Ω : Type} [Field K] [Fintype K] [Field L] [Fintype L] [Field Ω]

theorem image_iff (θ : L →+* Ω) (z : Ω) :
    (∃ w : L, θ w = z) ↔ z ^ Fintype.card L = z := by
  classical
  constructor
  · rintro ⟨w,rfl⟩
    rw [← map_pow, FiniteField.pow_card]
  · intro h
    have d : Fintype.card L = (X ^ Fintype.card L - X : L[X]).natDegree :=
      (FiniteField.X_pow_card_sub_X_natDegree_eq L Fintype.one_lt_card).symm
    have r := roots_map_of_injective_of_card_eq_natDegree θ.injective
      (p := X ^ Fintype.card L - X)
      (by rw [FiniteField.roots_X_pow_card_sub_X, ← Finset.card_def, Finset.card_univ, ← d])
    rw [FiniteField.roots_X_pow_card_sub_X, Polynomial.map_sub, Polynomial.map_pow, map_X] at r
    have hz : z ∈ (X ^ Fintype.card L - X : Ω[X]).roots :=
      (mem_roots (FiniteField.X_pow_card_sub_X_ne_zero Ω Fintype.one_lt_card)).mpr
        (by simp [IsRoot.def,h])
    rw [← r, Multiset.mem_map] at hz
    obtain ⟨w,_,hw⟩ := hz
    exact ⟨w,hw⟩

theorem fixed [Fintype I] (p : Equiv.Perm I) {m n q : ℕ}
    (h : Fintype.card I ≤ m) (hn : m.factorial ∣ n)
    (u : I → Ω) (hu : ∀ i, u (p i) = u i ^ q) (i : I) :
    u i ^ (q ^ n) = u i := by
  have hd : Nat.card (Equiv.Perm I) ∣ n := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card]
    exact (Nat.factorial_dvd_factorial h).trans hn
  have hp : p ^ n = 1 := by
    obtain ⟨r,hr⟩ := hd
    rw [hr, pow_mul, pow_card_eq_one', one_pow]
  have hm : ∀ k, u ((p ^ k) i) = u i ^ (q ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k hk => rw [pow_succ',Equiv.Perm.mul_apply,hu,hk,pow_succ q,← pow_mul]
  simpa only [hp,Equiv.Perm.one_apply] using (hm n).symm

theorem permuted [Fintype I] [Algebra K L] (θ : L →+* Ω)
    {m : ℕ} (h : Fintype.card I ≤ m) (hn : m.factorial ∣ Module.finrank K L)
    (u : I → J → Ω) (p : Equiv.Perm I)
    (hu : ∀ i j, u (p i) j = u i j ^ Fintype.card K) :
    ∃ v : I → J → L, ∀ i j, θ (v i j) = u i j := by
  have aux (i : I) (j : J) : ∃ w : L, θ w = u i j := by
    rw [image_iff, Module.card_eq_pow_finrank (K := K)]
    exact fixed p h hn (fun k => u k j) (fun k => hu k j) i
  choose v hv using aux
  exact ⟨v,hv⟩

theorem roots [Algebra K L] [Algebra K Ω] (θ : L →+* Ω)
    {m : ℕ} (hn : m.factorial ∣ Module.finrank K L)
    (f : K[X]) (hf : f ≠ 0) (hd : f.natDegree ≤ m)
    {z : Ω} (hz : aeval z f = 0) : ∃ w : L, θ w = z := by
  classical
  let s := (f.aroots Ω).toFinset
  let F := FiniteField.frobeniusAlgHom K Ω
  have hs (x : Ω) : x ∈ s ↔ aeval x f = 0 := by
    rw [show s = (f.aroots Ω).toFinset from rfl,Multiset.mem_toFinset,mem_aroots,and_iff_right hf]
  let g : s → s := fun x => ⟨F x.val,(hs _).mpr (by
    rw [aeval_algHom_apply,(hs _).mp x.property,map_zero])⟩
  have hg : Function.Injective g := fun _ _ he => Subtype.ext
    (F.injective (congrArg Subtype.val he))
  let p : Equiv.Perm s := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  have hc : Fintype.card s ≤ m := by
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_le (f.aroots Ω)).trans (f.card_roots_map_le_natDegree.trans hd)
  rw [image_iff,Module.card_eq_pow_finrank (K := K)]
  exact fixed p hc hn (fun x => x.val) (fun _ => rfl) (⟨z,(hs _).mpr hz⟩ : s)

end Holant.Oracle.Extension
