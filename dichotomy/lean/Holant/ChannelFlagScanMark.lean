import Holant.ChannelFlagScanOrderLabels
import Holant.ChannelFlagScanSeparate

/-!
# Recovering every individual label from total-label projections
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Controlled.Axes Link
open scoped Classical Kronecker

variable {K I D : Type} [Field K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [Fintype D] [DecidableEq D]
    (e : Word X ↪ D) (i : I) {G : View K D}

variable (p : D → D) (m : ∀ j, X j → D)

omit [∀ i, Fintype (X i)] in
theorem axis_diagonal (f : X i → K) :
    axis i (diagonal f) = diagonal (fun x : Word X => f (x i)) := by
  ext x y
  by_cases hu : ∀ j, j ≠ i → x j = y j
  · rw [axis_at i _ x y hu]
    by_cases h : x i = y i
    · have he : x = y := funext fun j => by
        by_cases hj : j = i
        · exact hj.symm ▸ h
        exact hu _ hj
      subst y; simp
    rw [diagonal_apply_ne _ h,diagonal_apply_ne _ (fun e => h (congrFun e i))]
  rw [axis_away i _ x y hu,diagonal_apply_ne _ (fun e => hu (fun j _ => congrFun e j))]

def admits (G : View K D) (f : X i → K) :=
  Stable G (extend e (axis i (diagonal f)))

set_option maxHeartbeats 700000 in
theorem admits_lin (a b : K) {f g : X i → K} (hf : admits e i G f) (hg : admits e i G g) :
    admits e i G (a • f + b • g) := by
  simp only [admits,axis_diagonal] at hf hg ⊢
  have h : diagonal (fun x : Word X => (a • f + b • g) (x i)) =
      a • diagonal (fun x : Word X => f (x i)) + b • diagonal (fun x : Word X => g (x i)) := by
    rw [← diagonal_smul,← diagonal_smul,diagonal_add]
    rfl
  rw [h]
  rw [extend,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul]
  exact (layer G 0).add_mem ((layer G 0).smul_mem a hf) ((layer G 0).smul_mem b hg)

theorem admits_mul {f g : X i → K} (hf : admits e i G f) (hg : admits e i G g) :
    admits e i G (f*g) := by
  simp only [admits,axis_diagonal] at hf hg ⊢
  have hu := hf.mul hg
  rw [← extend_mul,diagonal_mul_diagonal] at hu
  exact hu

theorem mark_stable [Nonempty (Word X)] (ha : Additive e p m) (hp : Fintype.card D < ringChar K)
    (hg : InBlocks p G.g) (h₀ : Stable G (extend e 1))
    (he : Stable (G.pair G) (gate e i K)) (t : D) :
    Stable G (extend e (axis i (projector K (m i) t))) := by
  have hu : admits e i G 1 := by
    rw [admits,axis_diagonal]
    rw [show diagonal (fun x : Word X => (1 : X i → K) (x i)) = 1 from diagonal_one]
    exact h₀
  apply interpolate (admits e i G) hu (fun a b => admits_lin e i a b)
    (fun {_ _} => admits_mul e i) (fun a => if m i a = t then 1 else 0)
  intro a b h
  have hm : m i a ≠ m i b := fun e => h (by rw [e])
  obtain ⟨s,hs⟩ := cast_distinct e i p m ha hp a b hm
  refine ⟨fun a => (counts e i p s a : K),?_,hs⟩
  rw [admits,← read_diagonal]
  exact (gate_carries e i he).apply (total_stable p hg s)

theorem scan [Nonempty (Word X)] (ha : Additive e p m) (hp : Fintype.card D < ringChar K)
    (hg : InBlocks p G.g) (h₀ : Stable G (extend e 1))
    (he : ∀ i, Stable (G.pair G) (gate e i K)) :
    Scanned e G.g G.w m := by
  refine ⟨stable.mp h₀,fun i => ⟨fun M r h => gate_carries e i (he i) r M h,?_⟩⟩
  exact fun t => stable.mp (mark_stable e i p m ha hp hg h₀ (he i) t)


end ReplayOp
end Holant.Channel.Filtration