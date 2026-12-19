import Holant.MachineRelayTables
import Holant.MachineRegisterSetup
import Holant.MachineWeylReflect

/-!
# Input to the Pauli solver before choosing any local coordinates

Only a packet of projectors and the local tables occur in this
presentation. An algebraic extension can be used for all tests of
the hypotheses. The eventual numerical answer remains in the base
field.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork
open Matrix Oracle.Chart Oracle.Chart.Weyl
attribute [local instance] portFinite portDecidable

structure Source (K : Type) [Field K] where
  v : ℕ
  n : ℕ
  r : Fin v → ℕ
  p : Wiring r n
  D : Fin n → Type
  I : Fin n → Type
  [df : ∀ e, Fintype (D e)]
  [de : ∀ e, DecidableEq (D e)]
  [dn : ∀ e, Nonempty (D e)]
  [tags : ∀ e, Fintype (I e)]
  Q : ∀ e, I e → Matrix (D e × D e) (D e × D e) K
  f : ∀ a, State p D a → K
  g : ∀ a, State p D a → K
  scale : Fin v → K

attribute [instance] Source.df Source.de Source.dn Source.tags

namespace Source
variable {K L Ω : Type} [Field K] [Field Ω] [Field L] [Algebra K Ω] [Algebra K L]
  {d w p : ℕ} (S : Source K)

def change (θ : K →+* L) (e : Fin S.n) (i : S.I e) := (S.Q e i).map θ

def value := eval S.p S.f

structure Valid (S : Source K) (d w : ℕ) (Ω : Type) [Field Ω] [Algebra K Ω] : Prop where
  width : ∀ e, Fintype.card (S.D e) ≤ d
  short : ∀ a, S.r a ≤ w
  size : ∀ e, Fintype.card (S.I e) = Fintype.card (S.D e) ^ 2
  cut : ∀ e, Cut (S.Q e)
  app : ∀ e, Applicable (Fintype.card (S.D e)) (S.change (algebraMap K Ω) e)
  norm : ∀ a, S.g a ⬝ᵥ S.f a = 1
  tested : ∀ a, ProductTest (resolution S.p (S.change (algebraMap K Ω)) a)
    ((algebraMap K Ω) ∘ S.f a) ((algebraMap K Ω) ∘ S.g a)
  live : ∀ a, S.scale a ≠ 0

theorem resolution_map (θ : L →ₐ[K] Ω) (a : Fin S.v) :
    (fun j i => (resolution S.p (S.change (algebraMap K L)) a j i).map θ.toRingHom) =
      resolution S.p (S.change (algebraMap K Ω)) a := by
  funext j i
  ext b c
  simp only [resolution]
  split <;> exact θ.commutes _

def equip [CharP L p] (θ : L →ₐ[K] Ω) (hp : d < p) (h : S.Valid d w Ω)
    (u : ∀ e, Table d (S.D e) L)
    (hu : ∀ e, (u e).Fits (S.change (algebraMap K L) e)) : Setup d L where
  v := S.v
  n := S.n
  r := S.r
  p := S.p
  D := S.D
  I := S.I
  Q := S.change (algebraMap K L)
  table := u
  fits := hu
  f := fun a => (algebraMap K L) ∘ S.f a
  g := fun a => (algebraMap K L) ∘ S.g a
  norm := fun a => by rw [← Follows.read,h.norm,map_one]
  tested := fun a => by
    apply ProductTest.reflect θ.toRingHom
    rw [S.resolution_map θ]
    have c (v : State S.p S.D a → K) :
        θ.toRingHom ∘ ((algebraMap K L) ∘ v) = (algebraMap K Ω) ∘ v := funext fun _ => θ.commutes _
    rw [c,c]
    exact h.tested a
  scale := (algebraMap K L) ∘ S.scale
  live := fun a => (map_ne_zero (algebraMap K L)).mpr (h.live a)
  units := Setup.large hp

theorem equip_value [CharP L p] (θ : L →ₐ[K] Ω) (hp : d < p) (h : S.Valid d w Ω)
    (u : ∀ e, Table d (S.D e) L)
    (hu : ∀ e, (u e).Fits (S.change (algebraMap K L) e)) :
    (S.equip θ hp h u hu).register.value = algebraMap K L S.value := by
  change eval S.p (fun a => (algebraMap K L) ∘ S.f a) = _
  simp only [value,eval,term,Function.comp_apply,map_sum,map_prod]

end Source
end Holant.Quadratic.Mixed.WeylNetwork
