import Holant.ClassicalFlowRecurrent
import Holant.ChannelFlagSurveySpots

/-! In a recurrent family of finite period every step has a projective reverse
obtained by an actual sequence of forward steps. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical ComplexOrder
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}

open Channel.Filtration.Physical (Input)
variable {f : Input ℂ D I} {x y z : W.Point} {n : ℕ}
  {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}


theorem Normalized.left (h : W.Normalized f A F) (g : W.Passage f x y M) :
    ∃ P : Matrix (SpaceAt y) (SpaceAt x) ℂ,P * M = 1 := by
  let U := (chosen F x).val
  let V := (chosen F y).val
  obtain ⟨c,hc,_,he⟩ := (h x y M g).2
  let Z := U * M * Vᵀ
  have hl : (c⁻¹ • Zᴴ) * Z = 1 := by
    rw [Matrix.smul_mul,show Zᴴ * Z = c • 1 from he,inv_smul_smul₀ hc.ne']
  have hv : Vᵀ * Vᴴᵀ = 1 := by
    rw [← Matrix.transpose_mul]
    change ((chosen F y).valᴴ * (chosen F y).val)ᵀ = _
    rw [rot_left,Matrix.transpose_one]
  refine ⟨Vᵀ * (c⁻¹ • Zᴴ) * U,?_⟩
  calc
    _ = Vᵀ * ((c⁻¹ • Zᴴ) * Z) * Vᴴᵀ := by
      dsimp only [Z]
      rw [Matrix.mul_assoc Vᵀ _ Vᴴᵀ,Matrix.mul_assoc _ _ Vᴴᵀ,Matrix.mul_assoc _ Vᵀ,hv,
        Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hl,Matrix.mul_one,hv]

theorem back_pair {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    {A : Matrix U X ℂ} {R : Matrix X U ℂ} {L : Matrix X Y ℂ} {T : Matrix Y X ℂ}
    (hr : R * A = 1) (ht : T * L = 1) :
    T * R * (A * L) = 1 := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc R,hr,Matrix.one_mul,ht]

theorem Leap.left (g : W.Leap f x y M) (h : W.Normalized f A F) : ∃ P : Matrix (SpaceAt y) (SpaceAt x) ℂ,P * M = 1 := by
  cases g with
  | pair u a c he i j b Q e =>
    obtain ⟨R,hr⟩ := h.left (.pair u a c he i j b Q)
    obtain ⟨T,ht⟩ := h.left e.passage
    exact ⟨T * R,back_pair hr ht⟩

theorem Travel.left (g : W.Travel f x y M) (h : W.Normalized f A F) : ∃ P : Matrix (SpaceAt y) (SpaceAt x) ℂ,P * M = 1 := by
  induction g with
  | refl => exact ⟨1,Matrix.one_mul _⟩
  | cons b _ ih =>
    obtain ⟨R,hr⟩ := b.left h
    obtain ⟨T,ht⟩ := ih
    exact ⟨T * R,by rw [Matrix.mul_assoc,← Matrix.mul_assoc R,hr,Matrix.one_mul,ht]⟩

theorem Travel.power {M : Op (SpaceAt x)} (g : W.Travel f x x M) (k : ℕ) :
    W.Travel f x x (M ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact .refl _
  | succ k ih => rw [pow_succ]; exact ih.append g

theorem Leap.reverse_of_period (g : W.Leap f x y M)
    (h : W.Normalized f A F) (hr : W.Recurrent f)
    (hp : W.Period f n) (hn : 0 < n) (hx : ¬W.hit f x) (hy : ¬W.hit f y) :
    ∃ P c,W.Travel f y x P ∧ c ≠ (0:ℂ) ∧ P * M = c • 1 := by
  obtain ⟨P,hP⟩ := hr _ _ hx _ g
  have hL := hP.append g.travel
  obtain ⟨c,hc⟩ := hp _ hy _ hL
  have c0 : c ≠ 0 := by
    intro e
    obtain ⟨R,hR⟩ := (hL.power n).left h
    rw [hc,e,zero_smul,Matrix.mul_zero] at hR
    exact zero_ne_one hR
  refine ⟨_,c,(hL.power (n-1)).append hP,c0,?_⟩
  rw [Matrix.mul_assoc,← pow_succ,Nat.sub_add_cancel hn,hc]

end Holant.Pauli.Sites.Selection
