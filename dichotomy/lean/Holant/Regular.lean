import Holant.Cone
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Substitution and restriction to a principal open set for scalar-saturated
cones. Regularity is a coordinate assertion that propagates through finite
sums, products and determinants. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Interpolation

variable {I J K : Type}

def Regular (f : (I → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial I ℂ, ∀ x, MvPolynomial.eval x P = f x

namespace Regular

variable {f g : (I → ℂ) → ℂ}

theorem const (a : ℂ) : Regular (fun _ : I → ℂ => a) :=
  ⟨MvPolynomial.C a, fun _ => MvPolynomial.eval_C a⟩

theorem var (i : I) : Regular (fun x : I → ℂ => x i) :=
  ⟨MvPolynomial.X i,fun _ => MvPolynomial.eval_X _⟩

theorem add (hf : Regular f) (hg : Regular g) : Regular (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p + q,fun x => by rw [map_add,hp,hq]⟩

theorem sub (hf : Regular f) (hg : Regular g) : Regular (fun x => f x - g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p - q,fun x => by rw [map_sub,hp,hq]⟩

theorem mul (hf : Regular f) (hg : Regular g) : Regular (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p * q,fun x => by rw [map_mul,hp,hq]⟩

theorem pow (hf : Regular f) (n : ℕ) : Regular (fun x => f x ^ n) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p ^ n,fun x => by rw [map_pow,hp]⟩

theorem sum [Fintype J] {w : (I → ℂ) → J → ℂ} (h : ∀ j, Regular (fun x => w x j)) :
    Regular (fun x => ∑ j, w x j) := by
  unfold Regular at h
  choose p hp using h
  exact ⟨∑ j, p j,fun x => by simp only [map_sum,hp]⟩

theorem prod [Fintype J] {w : (I → ℂ) → J → ℂ} (h : ∀ j, Regular (fun x => w x j)) :
    Regular (fun x => ∏ j, w x j) := by
  unfold Regular at h
  choose p hp using h
  exact ⟨∏ j, p j,fun x => by simp only [map_prod,hp]⟩

theorem det [Fintype J] [DecidableEq J] {A : (I → ℂ) → Matrix J J ℂ}
    (h : ∀ i j, Regular (fun x => A x i j)) : Regular (fun x => (A x).det) := by
  unfold Regular at h
  choose p hp using h
  refine ⟨(Matrix.of p).det, fun x => ?_⟩
  rw [RingHom.map_det]
  have e : (Matrix.of p).map (MvPolynomial.eval x) = A x := by ext; exact hp _ _ _
  exact congrArg Matrix.det e

theorem eval {g : (I → ℂ) → J → ℂ} (hg : ∀ j, Regular (fun x => g x j))
    (P : MvPolynomial J ℂ) : Regular (fun x => MvPolynomial.eval (g x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (const (I := I) a)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp => simpa only [map_mul,MvPolynomial.eval_X] using hp.mul (hg j)

theorem comp {g : (I → ℂ) → J → ℂ} {f : (J → ℂ) → ℂ} (hf : Regular f)
    (hg : ∀ j, Regular (fun x => g x j)) : Regular (fun x => f (g x)) := by
  obtain ⟨p,hp⟩ := hf
  simpa only [hp] using eval hg p

theorem transfer {x : I → ℂ} {S : Set (I → ℂ)} (hf : Regular f)
    (hx : x ∈ hull S) (h : ∀ v ∈ S, f v = 0) : f x = 0 := by
  obtain ⟨p,hp⟩ := hf
  rw [← hp]
  exact hx p fun v hv => (hp v).trans (h v hv)

end Regular

variable {S : Set (I → ℂ)} {T : Set (J → ℂ)} {v : I → ℂ}
  {f : (I → ℂ) → J → ℂ}

theorem hull_substitution (hf : ∀ j, Regular (fun x => f x j))
    (h : ∀ x ∈ S, f x ∈ hull T) (hv : v ∈ hull S) : f v ∈ hull T := by
  intro P hP
  exact (Regular.eval hf P).transfer hv (fun x hx => h x hx P hP)

theorem cone_substitution [Fintype J] (hf : ∀ j, Regular (fun x => f x j))
    (hs : ∀ x ∈ S, ∀ a : ℂ, ∃ b : ℂ, f (a • x) = b • f x)
    (h : ∀ x ∈ S, f x ∈ cone T) (hv : v ∈ cone S) : f v ∈ cone T := by
  apply hull_substitution (T := scaling T) hf _ hv
  rintro _ ⟨a,x,hx,rfl⟩
  obtain ⟨b,he⟩ := hs x hx a
  rw [he]
  exact cone_smul (h x hx) b

theorem hull_restrict {g : (I → ℂ) → ℂ} (hg : Regular g) (hv : v ∈ hull S)
    (hne : g v ≠ 0) : v ∈ hull {x | x ∈ S ∧ g x ≠ 0} := by
  intro P hP
  have h : Regular (fun x => MvPolynomial.eval x P) := ⟨P,fun _ => rfl⟩
  apply (mul_eq_zero.mp ((hg.mul h).transfer hv ?_)).resolve_left hne
  intro x hx
  by_cases hz : g x = 0
  · exact mul_eq_zero.mpr (.inl hz)
  · exact mul_eq_zero.mpr (.inr (hP x ⟨hx,hz⟩))

theorem cone_restrict {g : (I → ℂ) → ℂ} (hg : Regular g) (hv : v ∈ cone S)
    (hs : ∀ x : I → ℂ, ∀ a : ℂ, g x = 0 → g (a • x) = 0) (hne : g v ≠ 0) :
    v ∈ cone {x | x ∈ S ∧ g x ≠ 0} := by
  apply hull_mono _ (hull_restrict hg hv hne)
  rintro _ ⟨⟨a,x,hx,rfl⟩,he⟩
  exact ⟨a,x,⟨hx,fun hz => he (hs x a hz)⟩,rfl⟩

theorem hull_witness {g : (I → ℂ) → ℂ} (hg : Regular g) (hv : v ∈ hull S)
    (hne : g v ≠ 0) : ∃ w ∈ S, g w ≠ 0 := by
  by_contra! h
  exact hne (hg.transfer hv h)

theorem hull_closed (S : Set (I → ℂ)) : IsClosed (hull S) := by
  let Z := {f : MvPolynomial I ℂ // ∀ v ∈ S, MvPolynomial.eval v f = 0}
  have he : hull S = ⋂ f : Z, {x | MvPolynomial.eval x f.val = 0} := by
    ext x
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    exact ⟨fun hv i => hv i.val i.property,fun hv f hf => hv ⟨f,hf⟩⟩
  rw [he]
  exact isClosed_iInter fun f => isClosed_eq (MvPolynomial.continuous_eval f.val) continuous_const

end Holant.Interpolation
