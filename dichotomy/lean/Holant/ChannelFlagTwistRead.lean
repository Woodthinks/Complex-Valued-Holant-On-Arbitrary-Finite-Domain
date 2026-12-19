import Holant.ChannelFlagUniformReduction

/-! Simultaneous transport of first and second moments through coordinate bijections. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Rigid
open Matrix Finset Controlled
open scoped Classical
variable {I K : Type} [Field K] [Fintype I] [DecidableEq I] {X Y : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (Y i)] (e : ∀ i,X i ≃ Y i)

omit [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)] in
theorem axis_relabel (i : I) (M : Matrix (Y i) (Y i) K) (x y : Word X) :
    Axes.axis i M (Equiv.piCongrRight e x) (Equiv.piCongrRight e y) =
      Axes.axis i (M.submatrix (e i) (e i)) x y := by
  apply prod_congr rfl
  intro j _
  change Axes.slot i M j (e j (x j)) (e j (y j)) =
    Axes.slot i (M.submatrix (e i) (e i)) j (x j) (y j)
  by_cases h : j = i
  · subst j
    simp [Axes.slot]
  simp [Axes.slot,h,Matrix.one_apply]

theorem mulVec_relabel (i : I) (M : Matrix (Y i) (Y i) K) {g : Word X → K} {h : Word Y → K}
    (hp : ∀ x,h (Equiv.piCongrRight e x) = g x) (x : Word X) :
    (Axes.axis i M *ᵥ h) (Equiv.piCongrRight e x) =
      (Axes.axis i (M.submatrix (e i) (e i)) *ᵥ g) x := by
  rw [Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct,← (Equiv.piCongrRight e).sum_comp]
  exact sum_congr rfl fun y _ => congrArg₂ (· * ·) (axis_relabel e i M x y) (hp y)

omit [∀ i,DecidableEq (X i)] [∀ i,DecidableEq (Y i)] in
theorem dot_relabel {f d : Word X → K} {g h : Word Y → K}
    (hf : ∀ x,g (Equiv.piCongrRight e x) = f x)
    (hd : ∀ x,h (Equiv.piCongrRight e x) = d x) :
    h ⬝ᵥ g = d ⬝ᵥ f := by
  rw [dotProduct,dotProduct,← (Equiv.piCongrRight e).sum_comp]
  exact sum_congr rfl fun x _ => congrArg₂ (· * ·) (hd x) (hf x)

theorem Uniform.relabel {f d : Word X → K} {g h : Word Y → K} (u : Uniform f d)
    (hf : ∀ x,g (Equiv.piCongrRight e x) = f x)
    (hd : ∀ x,h (Equiv.piCongrRight e x) = d x) : Uniform g h := by
  have ht (i : I) (M : Matrix (Y i) (Y i) K) :
      trace (M.submatrix (e i) (e i)) = trace M :=
    (e i).sum_comp (fun x => M x x)
  refine ⟨(dot_relabel e hf hd).trans_ne u.mass,fun i => ?_,fun i j hne => ?_⟩
  · obtain ⟨c,hc,he⟩ := u.single i
    exact ⟨c,hc,fun M => by rw [dot_relabel e (mulVec_relabel e i M hf) hd,he,ht]⟩
  obtain ⟨c,he⟩ := u.pair i j hne
  exact ⟨c,fun M N => by
    rw [dot_relabel e (mulVec_relabel e i M (mulVec_relabel e j N hf)) hd,he,ht,ht]⟩

end Holant.Channel.Filtration.Rigid
