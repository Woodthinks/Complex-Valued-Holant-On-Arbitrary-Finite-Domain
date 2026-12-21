import Holant.Noetherian
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Fin

/-! Scalar-saturated Zariski closure and simultaneous substitution.
The degree-zero test deals with an empty supply. No bound on the degrees
is needed for the equivalence. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Interpolation

open MvPolynomial

variable {I J : Type}

def hull (S : Set (I → ℂ)) : Set (I → ℂ) :=
  {p | ∀ f : MvPolynomial I ℂ, (∀ v ∈ S, eval v f = 0) → eval p f = 0}

def scaling (S : Set (I → ℂ)) : Set (I → ℂ) :=
  {p | ∃ a : ℂ, ∃ v ∈ S, a • v = p}

def cone (S : Set (I → ℂ)) := hull (scaling S)

def power (n : ℕ) (p : I → ℂ) (y : Fin n → I) := ∏ i, p (y i)

def layer (S : Set (I → ℂ)) (n : ℕ) := Submodule.span ℂ (power n '' S)

theorem subset_hull (S : Set (I → ℂ)) : S ⊆ hull S :=
  fun _ hp _ h => h _ hp

theorem subset_cone (S : Set (I → ℂ)) : S ⊆ cone S :=
  fun v hv => subset_hull _ ⟨1,v,hv,one_smul ℂ v⟩

theorem hull_mono {S T : Set (I → ℂ)} (h : S ⊆ T) : hull S ⊆ hull T :=
  fun _ hp f hf => hp f fun v hv => hf v (h hv)

theorem hull_idem (S : Set (I → ℂ)) : hull (hull S) = hull S :=
  Set.Subset.antisymm (fun _ hp f hf => hp f fun _ hv => hv f hf) (subset_hull _)

theorem finite_equations [Fintype I] (S : Set (I → ℂ)) :
    ∃ t : Finset (MvPolynomial I ℂ), ∀ v, v ∈ hull S ↔ ∀ f ∈ t, eval v f = 0 := by
  classical
  let Z := {f : MvPolynomial I ℂ // ∀ v ∈ S, eval v f = 0}
  obtain ⟨s,h⟩ := Directed.finite_zero_subfamily (fun f : Z => f.val)
  refine ⟨s.image Subtype.val,fun v => ?_⟩
  simp only [Finset.forall_mem_image]
  refine Iff.trans ?_ (h (eval v))
  exact ⟨fun hv i => hv i.val i.property,fun hv f hf => hv ⟨f,hf⟩⟩

def line (v : I → ℂ) : MvPolynomial I ℂ →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X)

theorem eval_line (v : I → ℂ) (P : MvPolynomial I ℂ) (t : ℂ) :
    (line v P).eval t = eval (t • v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [line]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.eval_mul,hp]
    simp [line,mul_comm t]

def slice (i : I) (n : ℕ) :
    ((Fin (n+1) → I) → ℂ) →ₗ[ℂ] ((Fin n → I) → ℂ) where
  toFun w y := w (Fin.cons i y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slice_power (i : I) (n : ℕ) (v : I → ℂ) :
    slice i n (power (n+1) v) = v i • power n v := by
  funext y
  simp [slice,power,Fin.prod_univ_succ]

theorem line_linear (P : MvPolynomial I ℂ) (n : ℕ) :
    ∃ L : Module.Dual ℂ ((Fin n → I) → ℂ), ∀ v,
      (line v P).coeff n = L (power n v) := by
  induction P using MvPolynomial.induction_on generalizing n with
  | C a =>
    cases n with
    | zero =>
      refine ⟨a • LinearMap.proj (fun i : Fin 0 => i.elim0),?_⟩
      intro v
      simp [line,power]
    | succ n => exact ⟨0,fun v => by simp [line]⟩
  | add p q hp hq =>
    obtain ⟨L,hL⟩ := hp n
    obtain ⟨M,hM⟩ := hq n
    exact ⟨L + M, fun v => by rw [map_add,Polynomial.coeff_add,hL,hM]; rfl⟩
  | mul_X p i hp =>
    cases n with
    | zero =>
      refine ⟨0, fun v => ?_⟩
      simp [line,← mul_assoc]
    | succ n =>
      obtain ⟨L,hL⟩ := hp n
      refine ⟨L.comp (slice i n),fun v => ?_⟩
      rw [LinearMap.comp_apply,slice_power,map_smul,smul_eq_mul,map_mul,
        show line v (X i) = Polynomial.C (v i) * Polynomial.X by simp [line],
        ← mul_assoc,Polynomial.coeff_mul_X,Polynomial.coeff_mul_C,hL,mul_comm]

variable {S : Set (I → ℂ)} {v : I → ℂ}

theorem mem_cone_of_powers (h : ∀ n, power n v ∈ layer S n) : v ∈ cone S := by
  intro P hP
  have hz (u : I → ℂ) (hu : u ∈ S) : line u P = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_line,Polynomial.eval_zero]
    exact hP _ ⟨t,u,hu,rfl⟩
  have hv : line v P = 0 := by
    ext n
    obtain ⟨L,hL⟩ := line_linear P n
    rw [hL,Polynomial.coeff_zero]
    have hker : layer S n ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,hu,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker,← hL,hz u hu,Polynomial.coeff_zero]
    exact hker (h n)
  simpa [eval_line] using congrArg (Polynomial.eval 1) hv


theorem power_smul (n : ℕ) (b : ℂ) (w : I → ℂ) :
    power n (b • w) = b ^ n • power n w := by
  funext y
  simp [power,Finset.prod_mul_distrib]

variable [Fintype I]

theorem power_functional (n : ℕ) (L : Module.Dual ℂ ((Fin n → I) → ℂ)) :
    ∃ f : MvPolynomial I ℂ, ∀ u, eval u f = L (power n u) := by
  classical
  refine ⟨∑ y : Fin n → I, (∏ i, X (y i)) * C (L (Pi.single y 1)), fun u => ?_⟩
  have e : ∑ y : Fin n → I, power n u y • (Pi.single y (1 : ℂ) : (Fin n → I) → ℂ) =
      power n u := by
    funext y
    simp [Finset.sum_apply,Pi.single_apply]
  conv => rhs; rw [← e]
  simp only [map_sum,map_mul,map_prod,eval_X,eval_C,map_smul,smul_eq_mul,power]

theorem power_mem_layer (hv : v ∈ cone S) (n : ℕ) : power n v ∈ layer S n := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := layer S n),
    Submodule.mem_dualCoannihilator]
  intro L hL
  obtain ⟨f,hf⟩ := power_functional n L
  rw [← hf]
  apply hv
  rintro _ ⟨b,x,hx,rfl⟩
  have h := (Submodule.mem_dualAnnihilator L).mp hL _ (Submodule.subset_span
    (Set.mem_image_of_mem (power n) hx))
  rw [hf,power_smul,map_smul,h,smul_zero]

theorem cone_iff : v ∈ cone S ↔ ∀ n, power n v ∈ layer S n :=
  ⟨power_mem_layer,mem_cone_of_powers⟩

theorem layer_le {T : Set (I → ℂ)} (h : S ⊆ cone T) (n : ℕ) : layer S n ≤ layer T n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  exact power_mem_layer (h hw) n

theorem cone_mono {T : Set (I → ℂ)} (h : S ⊆ cone T) : cone S ⊆ cone T :=
  fun _ hx => mem_cone_of_powers fun n => layer_le h n (power_mem_layer hx n)

theorem cone_idem (S : Set (I → ℂ)) : cone (cone S) = cone S :=
  Set.Subset.antisymm (cone_mono (Set.Subset.refl _)) (subset_cone _)

theorem cone_smul (hv : v ∈ cone S) (a : ℂ) : a • v ∈ cone S := by
  apply mem_cone_of_powers
  intro n
  rw [power_smul]
  exact Submodule.smul_mem _ _ (power_mem_layer hv n)

end Holant.Interpolation
