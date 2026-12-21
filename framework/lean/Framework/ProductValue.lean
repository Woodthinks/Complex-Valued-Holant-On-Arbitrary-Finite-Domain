import Framework.ProductMenu

/-! Synchronized state sums and the passing language for an arbitrary prescribed transfer menu. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
noncomputable section
namespace Holant.Framework.Paths.Menu
open Matrix Structure

variable {D L : Type} [Fintype D] [DecidableEq D] [DecidableEq L] (G : Menu D)
variable {B : Type} {b : Bool}

theorem paths (i) : Tile G.words Set.univ (G.X (L := L) b i) := by
  rcases i with _|i
  · exact Tile.wire
  change Fin (G.n+1) at i
  cases i using Fin.cases with
  | zero =>
    have a := Tile.fourPairs G.words.one_mem G.words.one_mem
    change Tile G.words Set.univ (pair (D := D))
    convert a using 1
    funext x
    simp only [pair,one_apply]
    split_ifs <;> simp_all
  | succ i => exact Tile.two (G.gen i)

theorem first (T : Diagram (G.extension L b) B) :
    Tile G.words Set.univ (T.graph.eval (G.X b)) :=
  Tile.network T.graph (G.X b) G.rev (G.paths (L := L))

variable [Fintype L]

theorem values (T : Diagram (G.extension L b) B) (x : B → D × L) :
    T.eval x=T.graph.eval (G.X b) (Prod.fst ∘ x) * T.graph.eval (G.Y b) (Prod.snd ∘ x) := by
  rw [Diagram.eval,G.data,Twin.synchronized]
  rfl

omit [Fintype D] in
theorem fixed [Fintype B] (T : Diagram (G.extension L b) B) :
    Signs.Fixed (T.graph.eval (G.Y b)) :=
  Signs.closed T.graph _ (G.signs b)

theorem passes [Nonempty D] [Nonempty L] : Directed.Passes (G.extension L false) := by
  let _ := (Fintype.equivFin L).addGroup
  intro T
  have p := (G.first T).passes G.rev
  have q := Translate.passes (Translate.network T.graph _ (G.flat (L := L)))
    (Signs.balanced (G.fixed T))
  rw [show T.eval=Bundled.join (T.graph.eval (G.X false)) (T.graph.eval (G.Y false)) from
    funext (G.values T)]
  exact Bundled.passes _ _ p q

omit [Fintype D] in
theorem second [Nonempty L] (T : Diagram (G.extension L b) Bool) :
    ∃ z : ℂ, ∀ i j : L,
      T.graph.eval (G.Y b) (fun c : Bool => if c then j else i)=z * (1 : Matrix L L ℂ) i j := by
  have a := G.fixed T
  obtain ⟨k⟩ := (inferInstance : Nonempty L)
  refine ⟨T.graph.eval (G.Y b) (fun _ => k),?_⟩
  intro i j
  rw [Matrix.one_apply]
  by_cases e : i=j
  · subst j
    rw [ite_eq_left rfl,mul_one]
    simpa [Function.comp_def] using a.perm (Equiv.swap k i) (fun _ => k)
  rw [ite_eq_right e,mul_zero]
  by_contra n
  have t := a.even _ n (Signs.pick i)
  rw [Fintype.sum_bool] at t
  simp [Signs.pick,e] at t

end Holant.Framework.Paths.Menu
