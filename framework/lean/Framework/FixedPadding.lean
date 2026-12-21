import Framework.FixedBalance
import Framework.FillGeneral

/-! Reduction from bounded arity to fixed arity with at most one additional blank state before the sign lift. The final diagram is bipartite even when the source contains loops. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.FixedLift
open Plans SignLayer

variable {D V E Q R : Type} [Fintype D] [Fintype Q] [Fintype R]
variable [DecidableEq D] [DecidableEq Q] [DecidableEq R]
variable (F : Alphabet D) (r : ℕ) (e : Index (Option D) R ≃ Q)

abbrev result := Filling.target F (deficit F r) e

theorem bipartite [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (k : small F r)
    {l : V → F.Label} {s : V → Bool} {w : Layout F.degree l E} (h : Colored w s) :
    ∃ (H : Instance (result F r e)) (c : ℕ),
      H.size ≤ (2+2*r)*Fintype.card V+Fintype.card E ∧ c ≤ H.size ∧
        Holant.partition H=(2:ℂ)^c * (wiring w).eval F.table Empty.elim := by
  let u := augment V w
  have hu : Colored u (sides s) := remains _ w h _
  let t := balance F r k h
  let v := matchEnds t
  have hv : Colored v (sides s) := colored_match t
  obtain ⟨H,c,z,hc,y⟩ := Filling.emit F (deficit F r) e (combine u v) (both u v hu hv)
  refine ⟨H,c,?_,hc.trans ((Nat.le_add_right _ _).trans z.ge),?_⟩
  · rw [z,Fintype.card_sum,Fintype.card_sum]
    apply le_trans (Nat.add_le_add_left
      (Nat.add_le_add_left (blank_bound F r (l := l) s) (Fintype.card E)) _)
    exact le_of_eq (by ring)
  erw [combined u (raw F.table) v,augment_eval] at y
  exact y

theorem forward (k : small F r) (G : Instance F) :
    ∃ (H : Instance (result F r e)) (c : ℕ),
      H.size ≤ (4+2*r)*G.size ∧ c ≤ H.size ∧
        Holant.partition G=Holant.partition H/(2:ℂ)^c := by
  let w : Layout F.degree G.graph.label (Fin G.edges) := Bond.ports G.graph
  obtain ⟨H,c,h,a,t⟩ := bipartite F r e k (Plans.bipartite F w)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
  refine ⟨H,c,h.trans ?_,a,?_⟩
  · unfold Diagram.size
    rw [add_mul,add_mul 4]
    omega
  have u : wiring w=G.graph := layout G.graph
  rw [t,divided,u,mul_div_cancel_left₀ _ (pow_ne_zero c (by norm_num : (2:ℂ)≠0))]
  rfl

theorem backward (G : Instance (result F r e)) :
    Holant.partition G=0 ∨ ∃ (H : Instance F) (n c : ℕ),
      H.size ≤ G.size ∧ n+c ≤ G.size ∧
        Holant.partition G=(Fintype.card Q : ℂ)^n * ((2:ℂ)^c * Holant.partition H) :=
  Filling.backward F (deficit F r) e G

end Holant.Framework.FixedLift
