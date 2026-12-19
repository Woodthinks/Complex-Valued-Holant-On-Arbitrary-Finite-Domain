import Holant.MachineChart
import Holant.MachinePeriodResidue

/-!
# Uniform periods for finite systems of equations

A fixed finite system has a degree bound independent of the component
field and the values of its parameters. The proof only needs a
hypothesis on the endomorphism fixing the parameters. In particular
it applies to any power of a finite-field Frobenius.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.System
open Period

variable {A B J : Type} [Fintype B] [Fintype J] (E : System A B J)

theorem sequence {Ω : ℕ → Type} [∀ i, Field (Ω i)] [∀ i, IsAlgClosed (Ω i)]
    (F : ∀ i, Ω i →+* Ω i) (a : ∀ i, A → Ω i) (ha : ∀ i t, F i (a i t) = a i t)
    (v : ∀ i, B → Ω i) (hv : ∀ i, E.Holds (a i) (v i)) :
    ∃ i, ∃ w : B → Ω i, E.Holds (a i) w ∧ ∀ b, (F i ^ i.factorial) (w b) = w b := by
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal (eventuallyZero Ω) proper
  let _ : Field ((∀ i, Ω i) ⧸ M) := Ideal.Quotient.field M
  let u := Ideal.Quotient.mk M
  have hu : ∀ x ∈ eventuallyZero Ω, u x = 0 := fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle hx)
  let _ := closed F u
  let c : A → ring F := fun j => ⟨fun i => a i j,1,Nat.zero_lt_one,
    fun i => by rw [pow_one,ha]⟩
  let b : B → ∀ i, Ω i := fun j i => v i j
  have g : E.Holds (fun j => (c j).val) b := by
    intro j
    exact funext fun i => (E.components _ _ i j).trans (hv i j)
  obtain ⟨w,hw⟩ := E.specialize (reduce F u ∘ c) (u ∘ b) (E.change u g)
  choose r hr using fun j => onto F u (w j)
  have hr' : ∀ j, u (E.run (fun t => (c t).val) (fun t => (r t).val) j) = 0 := by
    intro j
    rw [E.map]
    have hwr : (fun j => u (r j).val) = (algebraMap (core F u) _) ∘ w :=
      funext fun j => congrArg Subtype.val (hr j)
    exact show E.run (fun t => u (c t).val) (fun t => u (r t).val) j = 0 from by
      rw [hwr]
      exact E.change (algebraMap (core F u) _) hw j
  obtain ⟨n,hn,h⟩ := together F Finset.univ r
  obtain ⟨i,hi,hz⟩ := simultaneous u _ hr' hu n
  refine ⟨i,fun t => (r t).val i,fun j => ?_,fun t => ?_⟩
  · exact (E.components (fun t => (c t).val) (fun t => (r t).val) i j).symm.trans (hz j)
  · exact multiple (F i) (h t (Finset.mem_univ _) i) (Nat.dvd_factorial hn hi)

theorem uniform {X : Type} {Ω : X → Type} [∀ i, Field (Ω i)] [∀ i, IsAlgClosed (Ω i)]
    (F : ∀ i, Ω i →+* Ω i) (a : ∀ i, A → Ω i) (ha : ∀ i t, F i (a i t) = a i t)
    (h : ∀ i, ∃ v : B → Ω i, E.Holds (a i) v) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, ∃ w : B → Ω i, E.Holds (a i) w ∧
      ∀ b, (F i ^ n) (w b) = w b := by
  classical
  by_contra! bad
  choose r hr using fun i : ℕ => bad i.factorial (Nat.factorial_pos _)
  choose v hv using fun i => h (r i)
  obtain ⟨i,w,hw,g⟩ := E.sequence (Ω := fun i => Ω (r i)) (fun i => F (r i))
    (fun i => a (r i)) (fun i => ha (r i)) v hv
  obtain ⟨b,hb⟩ := hr i w hw
  exact hb (g b)

end Holant.Oracle.Chart.System
