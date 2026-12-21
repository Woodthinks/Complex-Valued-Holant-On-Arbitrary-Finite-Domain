import Framework.BlockCopies

/-! Grouping equal labels by a port-preserving permutation of vertices. The graph is selected from counts and incidences alone, simultaneously for all weight tables. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Powers


variable {I V E B D : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable (m : I → ℕ) (l : V → I)

def count (l : V → I) (i : I) := Fintype.card {v // l v=i}

abbrev Batches (m : I → ℕ) (l : V → I) := (Σ i, Fin (count l i / m i))

def joints (m : I → ℕ) (l : V → I) (w : Batches m l) := w.1

theorem order_bound : Fintype.card (Batches m l) ≤ Fintype.card V := by
  have e := Fintype.card_congr (Equiv.sigmaFiberEquiv l)
  rw [Fintype.card_sigma] at e
  rw [← e,Fintype.card_sigma]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.card_fin]
  exact Nat.div_le_self _ _

omit [Fintype I] in
theorem batch (k : ∀ i, m i ∣ count l i) :
    ∃ e : Copies m (joints m l) ≃ V, ∀ v, l (e v)=joints m l v.1 := by
  let H (i : I) := Fin (count l i / m i) × Fin (m i)
  let a (i : I) : H i ≃ {v // l v=i} := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.div_mul_cancel (k i)];rfl)
  let q : Copies m (joints m l) ≃ Σ i, H i :=
    ⟨fun w => ⟨w.1.1,w.1.2,w.2⟩,fun x => ⟨⟨x.1,x.2.1⟩,x.2.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact ⟨q.trans ((Equiv.sigmaCongrRight a).trans (Equiv.sigmaFiberEquiv l)),
    fun v => (a _ (q v).2).property⟩

variable {r : I → ℕ} [Fintype E] [DecidableEq E] [Fintype D]

theorem regroup (G : Wiring r V E B) (k : ∀ i, m i ∣ count G.label i) :
    ∃ H : Wiring (arities m r) (Batches m G.label) E B, H.label=joints m G.label ∧
      ∀ (f : (i : I) → (Fin (r i) → D) → ℂ) x, H.eval (weight m f) x=G.eval f x := by
  obtain ⟨e,h⟩ := batch m G.label k
  let U := G.rename e (Equiv.refl E)
  have u : U.label=(fun v => joints m G.label v.1) := funext h
  have t : ∃ H : Wiring (arities m r) (Batches m G.label) E B,
      H.label=joints m G.label ∧ ∀ (f : (i : I) → (Fin (r i) → D) → ℂ) x,
        H.eval (weight m f) x=U.eval f x := by
    clear_value U
    obtain ⟨L,p⟩ := U
    change L=_ at u
    subst L
    let H : Wiring (arities m r) (Batches m G.label) E B :=
      ⟨joints m G.label,(ordering m r _).symm.trans p⟩
    have v : split m H=⟨fun w => joints m G.label w.1,p⟩ := by
      unfold split H
      simp
      ext; simp
    exact ⟨H,rfl,fun f x => (split_eval m f H x).symm.trans (by rw [v])⟩
  obtain ⟨H,s,w⟩ := t
  exact ⟨H,s,fun f x => (w f x).trans (G.eval_rename f e (Equiv.refl E) x)⟩

end Holant.Framework.Powers
