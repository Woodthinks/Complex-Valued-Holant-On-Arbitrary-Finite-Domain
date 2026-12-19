import Holant.ChannelFlagCompact

/-!
# Barycenters of finitely many weighted flags

The minimum of the expected squared distance is unique. The formula by
filtration gaps shows that only the expected volumes on subspaces are
needed to identify it, even across different lists of samples.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

theorem bound_at_minimum {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → a ≤ (1-t)*a + t*b - t*(1-t)*c) : a+c ≤ b := by
  by_contra! hn
  have hc : 0 < c := by linarith
  let t := (a+c-b)/(2*c)
  have hp : 0 < 2*c := by linarith
  have ht : 0 < t := div_pos (by linarith) hp
  have hu : t ≤ 1 := (div_le_one hp).mpr (by linarith)
  have he : t * (2*c) = a+c-b := div_mul_cancel₀ _ hp.ne'
  have e : b-a-c+t*c < 0 := by linarith
  have g := mul_neg_of_pos_of_neg ht e
  linarith [h t ht hu]

structure Law (I : Type) [Fintype I] where
  mass : I → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace Law

variable [Fintype I] [Fintype J] (p : Law I) (q : Law J)

def avg (f : I → ℝ) : ℝ := ∑ i, p.mass i * f i

theorem mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : p.avg f ≤ p.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

theorem const (a : ℝ) : p.avg (fun _ => a) = a := by
  rw [avg,← sum_mul,p.total,one_mul]

theorem add (f g : I → ℝ) : p.avg (fun i => f i + g i) = p.avg f + p.avg g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

theorem sub (f g : I → ℝ) : p.avg (fun i => f i - g i) = p.avg f - p.avg g := by
  simp only [avg,mul_sub,Finset.sum_sub_distrib]

theorem scale (a : ℝ) (f : I → ℝ) : p.avg (fun i => a*f i) = a*p.avg f := by
  simp only [avg,Finset.mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem sum {A : Type} (s : Finset A) (f : I → A → ℝ) :
    p.avg (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, p.avg (fun i => f i j) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]

variable [Finite V] [FiniteDimensional K V] (x : I → Flag K V) (y : J → Flag K V)

def error (z : Flag K V) := p.avg (fun i => squared z (x i))

theorem continuous_error : Continuous (p.error x) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_squared (x i))

theorem exists_min : ∃ z, ∀ w, p.error x z ≤ p.error x w := by
  let b := Module.finBasis K V
  let z := frame b (fun _ => 0) (by intro i; norm_num)
  obtain ⟨a,_,h⟩ := isCompact_univ.exists_isMinOn ⟨z,Set.mem_univ _⟩
    (p.continuous_error x).continuousOn
  exact ⟨a,fun _ => h (Set.mem_univ _)⟩

def center := (p.exists_min x).choose

theorem least (z : Flag K V) : p.error x (p.center x) ≤ p.error x z :=
  (p.exists_min x).choose_spec z

theorem variance (w : Flag K V) :
    p.error x (p.center x) + squared (p.center x) w ≤ p.error x w := by
  refine bound_at_minimum (p.least x w) (fun t ht hu => ?_)
  let z := segment (p.center x) w ht.le hu
  have h := p.mono (fun i => (segment_between (p.center x) w ht.le hu).strong ht.le hu (x i))
  rw [p.sub,p.const,p.add,p.scale,p.scale] at h
  exact (p.least x z).trans h

def Agree : Prop :=
  ∀ U : Submodule K V,
    p.avg (fun i => volume (restrict (x i) U)) = q.avg (fun j => volume (restrict (y j) U))

theorem top_volume (z : Flag K V) : volume (restrict z ⊤) = volume z := by
  let U := level z 1 (by norm_num)
  have e : U = ⊤ := eq_top_iff.mpr (fun v _ => z.upper v)
  refine (congrArg (fun S : Submodule K V => volume (restrict z S)) e.symm).trans ?_
  change volume (restrict z (level z 1 _)) = _
  rw [volume_slice (first_common z z) (first_common z z) _,volume_eq (first_common z z),
    filter_true_of_mem (fun i _ => z.upper (common z z i))]

variable {p q x y}

theorem Agree.pair (h : Agree p q x y) (z : Flag K V) :
    p.avg (fun i => pairing (x i) z) = q.avg (fun j => pairing (y j) z) := by
  obtain ⟨s,f,_,hg⟩ := gap_pairing z
  simp only [hg,p.sub,q.sub,p.sum,q.sum,p.scale,q.scale]
  have htop := h ⊤
  simp only [top_volume] at htop
  rw [htop]
  exact congrArg (_ - ·) (sum_congr rfl fun u _ => congrArg (f u * ·) (h _))

theorem Agree.difference (h : Agree p q x y) (z w : Flag K V) :
    p.error x z - p.error x w = q.error y z - q.error y w := by
  simp only [error,squared,Law.sub,Law.add,Law.const,Law.scale,
    show ∀ i, pairing z (x i) = pairing (x i) z from fun _ => pairing_comm _ _,
    show ∀ i, pairing z (y i) = pairing (y i) z from fun _ => pairing_comm _ _,
    show ∀ i, pairing w (x i) = pairing (x i) w from fun _ => pairing_comm _ _,
    show ∀ i, pairing w (y i) = pairing (y i) w from fun _ => pairing_comm _ _]
  rw [h.pair z,h.pair w]
  ring

theorem Agree.centers (h : Agree p q x y) : p.center x = q.center y := by
  apply squared_zero.mp
  have e := h.difference (p.center x) (q.center y)
  have a := p.variance x (q.center y)
  have b := q.least y (p.center x)
  exact le_antisymm (by linarith) (squared_nonneg _ _)

end Law

end Holant.Channel.Filtration
