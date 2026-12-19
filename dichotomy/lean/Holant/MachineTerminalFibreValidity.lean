import Holant.MachineRegisterGauge
import Holant.MachineFibreRelayValid

/-! A joint terminal change of coordinates preserves the registered tests
and the local pure-pair factorization. This constructs the solver's
validity certificate from the numerical table and its paired slot gauges. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix
open scoped Classical

variable {K R J : Type} [Field K] [Fintype R] [Fintype J]
  {D : R → Type} {A H : J → Type} [∀ i, Fintype (D i)]
  [∀ j, Fintype (A j)] [∀ j, Fintype (H j)]

def tileChange (U : ∀ i, Matrix (D i) (D i) K)
    (S : ∀ j, Matrix (A j) (A j) K) (T : ∀ j, Matrix (H j) (H j) K)
    (f : (∀ i,D i) → (∀ j,A j) → (∀ j,H j) → K)
    (r : ∀ i,D i) (x : ∀ j,A j) (y : ∀ j,H j) : K :=
  ∑ a : ∀ i,D i, ∑ p : ∀ j,A j, ∑ q : ∀ j,H j,
    kron U r a * (∏ j, S j (x j) (p j) * T j (y j) (q j)) * f a p q

private theorem pure_change_sum (S : ∀ j, Matrix (A j) (A j) K)
    (T : ∀ j, Matrix (H j) (H j) K) (M : ∀ j, Matrix (H j) (A j) K)
    (x : ∀ j,A j) (y : ∀ j,H j) :
    (∑ p : ∀ j,A j, ∑ q : ∀ j,H j, ∏ j, (S j (x j) (p j) * T j (y j) (q j)) * M j (q j) (p j)) =
      ∏ j, (T j * M j * (S j)ᵀ) (y j) (x j) := by
  let t (j : J) (z : A j × H j) := (S j (x j) z.1 * T j (y j) z.2) * M j z.2 z.1
  let split : (∀ j,A j × H j) ≃ (∀ j,A j) × (∀ j,H j) :=
    ⟨fun z => (fun j => (z j).1,fun j => (z j).2),fun z j => (z.1 j,z.2 j),
      fun _ => rfl,fun _ => rfl⟩
  calc
    _ = ∑ z : (∀ j,A j) × (∀ j,H j), ∏ j,t j (z.1 j,z.2 j) :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ z : ∀ j,A j × H j, ∏ j,t j (z j) := by
      symm
      exact Fintype.sum_equiv split _ _ (fun _ => rfl)
    _ = ∏ j, ∑ z : A j × H j,t j z := (Fintype.prod_sum t).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      rw [Fintype.sum_prod_type]
      symm
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro p _
      rw [Matrix.mul_apply,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      simp only [t,Matrix.transpose_apply]
      ring

theorem tileChange_factor (U : ∀ i, Matrix (D i) (D i) K)
    (S : ∀ j, Matrix (A j) (A j) K) (T : ∀ j, Matrix (H j) (H j) K)
    (f : (∀ i,D i) → (∀ j,A j) → (∀ j,H j) → K)
    (g : (∀ i,D i) → K) (M : ∀ j, Matrix (H j) (A j) K)
    (factor : ∀ a p q, f a p q = g a * ∏ j, M j (q j) (p j))
    (r : ∀ i,D i) (x : ∀ j,A j) (y : ∀ j,H j) :
    tileChange U S T f r x y = (kron U *ᵥ g) r * ∏ j, (T j * M j * (S j)ᵀ) (y j) (x j) := by
  let t (j : J) (p : A j) (q : H j) := (S j (x j) p * T j (y j) q) * M j q p
  calc
    _ = ∑ a, (kron U r a * g a) * (∑ p : ∀ j,A j, ∑ q : ∀ j,H j, ∏ j,t j (p j) (q j)) := by
      unfold tileChange
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      simp only [t,factor,Finset.prod_mul_distrib]
      ring
    _ = (kron U *ᵥ g) r * (∑ p : ∀ j,A j, ∑ q : ∀ j,H j, ∏ j,t j (p j) (q j)) := by
      change _ = (∑ a, kron U r a * g a) * _
      rw [Finset.sum_mul]
    _ = _ := congrArg ((kron U *ᵥ g) r * ·) (pure_change_sum S T M x y)

end Holant.Oracle.Chart.Weyl

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Matrix Oracle.Chart Oracle.Chart.Weyl
open Channel.Filtration.Rigid
open scoped Classical
attribute [local instance] portFinite portDecidable

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {B : Fibre K} {d w : ℕ}

/-- A site comparison supplies the physical slot changes, the source
registered certificate, and the exact restricted-table equality in the
computed chart. The new pure tables and all tests then follow. -/
structure TerminalComparison (B : Fibre K) (Ω : Type) [Field Ω] [Algebra K Ω] (v : Fin B.reg.v) where
  Tag : Fin (B.reg.r v) → Type
  [tags : ∀ i, Nonempty (Tag i)]
  old : ∀ i, Tag i → Relay.Label (Port B.reg.p B.reg.D v i) Ω
  registered : State B.reg.p B.reg.D v → Ω
  regTest : Tested old registered
  slot : ∀ i, Matrix (Port B.reg.p B.reg.D v i) (Port B.reg.p B.reg.D v i) Ω
  unslot : ∀ i, Matrix (Port B.reg.p B.reg.D v i) (Port B.reg.p B.reg.D v i) Ω
  slot_inv : ∀ i, slot i * unslot i = 1
  unslot_inv : ∀ i, unslot i * slot i = 1
  label : ∀ i j, resolution B.reg.p (B.reg.change (algebraMap K Ω)) v i j = 0 ∨
    ∃ q, resolution B.reg.p (B.reg.change (algebraMap K Ω)) v i j = moved slot unslot old i q
  first : ∀ j, Matrix (B.A v j) (B.A v j) Ω
  last : ∀ j, Matrix (B.H v j) (B.H v j) Ω
  unfirst : ∀ j, Matrix (B.A v j) (B.A v j) Ω
  unlast : ∀ j, Matrix (B.H v j) (B.H v j) Ω
  undo_first : ∀ j, unfirst j * first j = 1
  undo_last : ∀ j, unlast j * last j = 1
  pure : ∀ j, Matrix (B.H v j) (B.A v j) Ω
  pure_live : ∀ j, pure j ≠ 0
  scalar : Ω
  scalar_live : scalar ≠ 0
  coefficients : ∀ r x y, (algebraMap K Ω) (B.data v r x y) =
    scalar * tileChange slot first last (fun r x y => registered r * ∏ j,pure j (y j) (x j)) r x y

attribute [instance] TerminalComparison.tags

namespace TerminalComparison

variable {v : Fin B.reg.v} (c : TerminalComparison B Ω v)

def localFactor : LocalFactor B Ω v where
  registered := c.scalar • (kron c.slot *ᵥ c.registered)
  pure := fun j => c.last j * c.pure j * (c.first j)ᵀ
  factor r x y := by
    rw [c.coefficients,tileChange_factor _ _ _ _ _ _ (fun _ _ _ => rfl)]
    simp only [Pieces.product,Pi.smul_apply,smul_eq_mul,mul_assoc]
    congr 4
    exact Subsingleton.elim _ _
  tested := (((c.regTest.gauge c.slot_inv c.unslot_inv).relabel c.label).scale c.scalar_live)

theorem retained_slice (z : B.Key v) (live : Pieces.head (B.data v) z ≠ 0) :
    ∃ a : Ω, a ≠ 0 ∧ (algebraMap K Ω) ∘ Pieces.main (B.data v) z =
      a • (kron c.slot *ᵥ c.registered) := by
  obtain ⟨a,unit,e⟩ := (c.localFactor.factor.anchor live).2.1
  exact ⟨a * c.scalar,mul_ne_zero unit c.scalar_live,e.trans (smul_smul _ _ _)⟩

theorem pure_slice (z : B.Key v) (live : Pieces.head (B.data v) z ≠ 0) (i : Fin (B.m v)) :
    ∃ a : Ω, a ≠ 0 ∧ (Pieces.arc (B.data v) z i).map (algebraMap K Ω) =
      a • (c.last i * c.pure i * (c.first i)ᵀ) :=
  (c.localFactor.factor.anchor live).2.2 i

include c in
theorem active : ∃ z, Pieces.head (B.data v) z ≠ 0 := by
  let f := c.localFactor
  have hreg : ∃ r, f.registered r ≠ 0 := by
    by_contra! empty
    obtain ⟨q,_,eq⟩ := f.tested
    rw [show f.registered = 0 from funext empty] at eq
    simp at eq
  have hpure (j : Fin (B.m v)) : ∃ a b, f.pure j b a ≠ 0 := by
    by_contra! zero
    have h0 : f.pure j = 0 := Matrix.ext fun b a => zero a b
    have hright : (c.first j)ᵀ * (c.unfirst j)ᵀ = 1 := by
      rw [← Matrix.transpose_mul,c.undo_first,Matrix.transpose_one]
    have h : c.unlast j * f.pure j * (c.unfirst j)ᵀ = c.pure j := by
      change c.unlast j * (c.last j * c.pure j * (c.first j)ᵀ) * (c.unfirst j)ᵀ = _
      rw [← Matrix.mul_assoc (c.unlast j),← Matrix.mul_assoc (c.unlast j),
        c.undo_last,Matrix.one_mul,Matrix.mul_assoc,hright,Matrix.mul_one]
    rw [h0,Matrix.mul_zero,Matrix.zero_mul] at h
    exact c.pure_live j h.symm
  obtain ⟨r,hr⟩ := hreg
  choose x y hz using hpure
  refine ⟨(r,x,y),fun zero => ?_⟩
  have hn : f.registered r * (∏ j, f.pure j (y j) (x j)) ≠ 0 :=
    mul_ne_zero hr (Finset.prod_ne_zero_iff.mpr fun j _ => hz j)
  have eq := f.factor r x y
  change B.data v r x y = 0 at zero
  rw [zero,map_zero] at eq
  exact hn eq.symm

end TerminalComparison

theorem valid_of_terminal_comparisons (bounds : B.Bounded d w)
    (packets : ∀ e, Source.EdgeCertificate B.reg Ω e)
    (terminal : ∀ v, TerminalComparison B Ω v) : B.Valid d w Ω :=
  valid_of_relay bounds packets (fun v => (terminal v).active) (fun v => (terminal v).localFactor)

end Holant.Quadratic.Mixed.WeylNetwork.Fibre
