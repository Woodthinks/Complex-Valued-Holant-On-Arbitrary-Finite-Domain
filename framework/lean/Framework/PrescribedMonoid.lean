import Framework.ProductTable

/-! For each finite menu of complex algebraic generators, two finite languages with the same amplified binary monoid and the same first obstruction have opposite directed tests. -/
set_option autoImplicit false
set_option maxHeartbeats 1020000
noncomputable section
namespace Holant.Framework.Paths.Menu
open Structure Matrix

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (G : Menu D)
variable (L : Type) [Fintype L] [DecidableEq L] [Nontrivial L]
variable (b : Bool)

def firstLabel : Fin (G.extension L b).count := (0:Fin (G.n+1))
def upper : Tensor (D × L) 4 := (G.extension L b).entry (G.firstLabel L b)

omit [Fintype D] [Nonempty D] [Fintype L] [Nontrivial L] in
theorem restrict (u : D) (x : Fin 4 → L) :
    G.upper L false (fun j => (u,x j))=Signs.equality4 L x := by
  change pair (fun _ => u)*Signs.equality4 L x=_
  simp [pair]

omit [Fintype D] [Fintype L] in
theorem copy : Indecomposable (G.upper L false) := by
  obtain ⟨u⟩ := (inferInstance : Nonempty D)
  refine ⟨fun z => (Signs.connected L).1 (funext fun x =>
      (G.restrict L u x).symm.trans (congrFun z _)),?_⟩
  intro s p t h
  apply (Signs.connected L).2 s p t
  apply (splits_iff_minors _ _).mpr
  intro x y
  let up := fun a : Fin 4 → L => fun i => (u,a i)
  have e := (splits_iff_minors _ _).mp h (up x) (up y)
  have eq (a c) : mix s (up a) (up c)=up (mix s a c) := by
    funext i
    simp only [mix,up]
    split <;> rfl
  rw [eq,eq] at e
  simpa only [up,G.restrict] using e

omit [Fintype D] [Nonempty D] [Fintype L] [Nontrivial L] in
theorem interaction (x : Fin 4 → D × L) :
    G.upper L true x=if x 0=x 1 ∧ x 2=x 3 then Bouquet.H Prod.snd (x 0) (x 2) else 0 := by
  change pair (Prod.fst ∘ x) * Signs.interaction L (Prod.snd ∘ x)=_
  simp only [pair,Signs.positive_entry,Function.comp_apply,Prod.ext_iff,Bouquet.H,Bouquet.h,id_eq]
  split_ifs <;> simp_all
  grind

theorem fails : ¬Directed.Passes (G.extension L true) := by
  obtain ⟨a,b,p⟩ := exists_pair_ne L
  obtain ⟨u⟩ := (inferInstance : Nonempty D)
  intro e
  let T := singleDiagram (G.extension L true) (G.firstLabel L true) Directed.order
  have t : T.eval=Bouquet.weighted (Bouquet.H Prod.snd) := by
    funext x
    refine (singleDiagram_eval (G.extension L true) (G.firstLabel L true) Directed.order x).trans ?_
    exact G.interaction L (x ∘ Directed.order)
  exact Bouquet.fails Prod.snd (i := (u,a)) (b := (u,b)) p (t ▸ e T)

theorem obstruction : HasQ (G.extension L b) := by
  cases b
  · let T := singleDiagram (G.extension L false) (G.firstLabel L false) (Equiv.refl _)
    have e : T.eval=G.upper L false := funext fun x => singleDiagram_eval _ _ _ x
    exact ⟨T,e.symm ▸ G.copy L⟩
  exact BinaryFactors.failure_column (G.fails L)

theorem prescribe :
    binary (G.extension L b)=(directions G.words).map (amp L) ∧
    InColumn (G.extension L b) .Q ∧ First (G.extension L b) (some 4) ∧
    (Directed.Passes (G.extension L b) ↔ b=false) := by
  have q := G.obstruction L b
  refine ⟨G.product_table L b,q,(four_iff _).mpr (witness_four_of_Q _ q),?_⟩
  cases b
  · exact ⟨fun _ => rfl,fun _ => G.passes⟩
  exact ⟨fun p => (G.fails L p).elim,fun e => (Bool.false_ne_true e.symm).elim⟩

end Holant.Framework.Paths.Menu
