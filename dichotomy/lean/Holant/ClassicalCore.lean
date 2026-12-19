import Holant.ClassicalSites

/-!
# Active supports of unnormalized sites

The isometric support basis is taken from a normalized ket. The
projection fixes every column of the original ket, with its original
complex scale. The projection is physically available.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder

namespace Change

variable {I X : Type} [Fintype I] [DecidableEq I] {B : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] {s : Finset I}
  (f : Config B → ℂ)

theorem reduced_scale (M : Change.Bundle B s X) (c : ℂ) :
    reduced (c • f) M = (c * star c) • reduced f M := by
  have he : unfoldAt (c • f) M (Bundle.view B sᶜ) rfl =
      c • unfoldAt f M (Bundle.view B sᶜ) rfl := rfl
  rw [reduced,he,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rfl

end Change

namespace Sites

open Change

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  (N : Sites S I B)

structure Core (p : Σ v, I v) where
  n : ℕ
  positive : 0 < n
  inc : Matrix (B p) (Fin n) ℂ
  dim : (N.rho p).rank = n
  iso : incᴴ * inc = 1
  gate : (N.position p).Allows S (inc * incᴴ)
  active : (inc * incᴴ) * N.rho p = N.rho p

theorem core_exists (p : Σ v, I v) : Nonempty (N.Core p) := by
  obtain ⟨v,i⟩ := p
  obtain ⟨c,hc,hn⟩ := Assembly.normalize (N.live v)
  obtain ⟨R⟩ := ((N.available v).scale c).active hn i
  have hs := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hr := R.rank
  rw [reduced_scale,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hs)] at hr
  refine ⟨⟨R.dim,R.live,R.V,hr,R.iso,R.gate,?_⟩⟩
  let L := Change.Bundle.one (Local I B v) i
  let M := Change.Bundle.view (Local I B v) ({i}ᶜ)
  have he : R.V * R.Vᴴ * reduced (c • N.ket v) L = reduced (c • N.ket v) L := by
    rw [reduced_eq _ L M rfl,← Matrix.mul_assoc,R.restore M]
  rw [reduced_scale,Matrix.mul_smul] at he
  exact smul_right_injective _ hs he

def core (p : Σ v, I v) := Classical.choice (N.core_exists p)

variable {N} {p : Σ v, I v}

theorem Core.restore (F : N.Core p) {Y : Type} [Fintype Y]
    (M : Change.Bundle (Local I B p.1) ({p.2}ᶜ) Y) :
    let R := unfoldAt (N.ket p.1) (Change.Bundle.one (Local I B p.1) p.2) M rfl
    F.inc * F.incᴴ * R = R := by
  apply Assembly.fixes_columns
  rw [← reduced_eq]
  exact F.active

theorem Core.bound (F : N.Core p) : F.n ≤ Fintype.card (B p) :=
  F.dim ▸ Matrix.rank_le_card_width (N.rho p)

end Sites

end Holant.Pauli

