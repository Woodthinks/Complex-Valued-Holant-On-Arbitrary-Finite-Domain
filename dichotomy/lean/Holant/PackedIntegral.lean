import Holant.MachineClosed
import Holant.ChannelFlagOperator
import Holant.Whole

/-! Lift the single integral alphabet to the product of all vertex tensors. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Modular
open Integral Channel.Filtration
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}
    (T : Model F) (G : Instance F)

def integral : Packed.Tensor (AdjoinRoot T.poly) (Many.Color G) D :=
  fun x => ∏ v, T.table (G.graph.label v) (Physical.layout (Many.ends G) D x v)

def scale := (T.denom : ℂ) ^ G.vertices

omit [Fintype D] in
theorem scale_ne : scale T G ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr T.denom_ne)

omit [Fintype D] in
theorem specialize_inj : Function.Injective (specialize T.α) := by
  rw [injective_iff_map_eq_zero]
  intro a h
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective a
  change Polynomial.aeval T.α p = 0 at h
  exact AdjoinRoot.mk_eq_zero.mpr (minpoly.isIntegrallyClosed_dvd T.integral h)

omit [Fintype D] in
theorem integral_map {K : Type} [Field K] (ρ : AdjoinRoot T.poly →+* K) :
    ρ ∘ integral T G = packed T ρ G := by
  funext x
  simp only [Function.comp_apply,integral,packed,Physical.pack,entries,map_prod]

theorem integral_complex :
    specialize T.α ∘ integral T G = Packed.ofOperator (scale T G • Many.network G) := by
  have e : Packed.ofOperator (scale T G • Many.network G) =
      scale T G • Packed.ofOperator (Many.network G) := rfl
  rw [e,Packed.ofOperator_network]
  funext x
  simp only [Function.comp_apply,integral,map_prod,T.scale,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Pi.smul_apply,smul_eq_mul,Physical.pack,scale]

theorem scaled_limit (R : Many.Representative G) :
    scale T G • R.val ∈ closure (Many.orbit (scale T G • Many.network G)) := by
  have m : Continuous (fun x : Many.Op (Many.Color G) D => scale T G • x) :=
    continuous_id'.const_smul (scale T G)
  refine closure_minimal (s := Many.orbit (Many.network G)) ?_
    (isClosed_closure.preimage m) R.limit
  rintro _ ⟨g,rfl⟩
  exact subset_closure ⟨g,by simp only [Many.act,mul_smul_comm,smul_mul_assoc]⟩

theorem equations (R : Many.Representative G)
    (p : MvPolynomial (Packed.Word (Many.Color G) D) ℂ)
    (h : Packed.equations (specialize T.α ∘ integral T G) p) :
    MvPolynomial.eval (Packed.ofOperator (scale T G • R.val)) p = 0 := by
  rw [integral_complex] at h
  exact Packed.equations_limit (scaled_limit T G R) p h

end Holant.Oracle.Modular
