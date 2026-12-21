import Framework.OddForward
import Framework.OddBackward

/-! Odd presentation over any sufficiently large finite set. This single statement collects the two graph translations with their size bounds and the structural properties of the translated menu. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.OddLift
open Structure Plans SignLayer

open scoped ComplexConjugate
variable {D Q : Type} [Fintype D] [Nonempty D] [Fintype Q] [DecidableEq D] [DecidableEq Q]
variable (F : Alphabet D) (p : ℕ)

structure Presentation (K : Alphabet Q) : Prop where
  labels : K.count=F.count+2
  shape : ∀ i, 0<K.arity i ∧ Odd (K.arity i) ∧ K.arity i ≡ p [MOD 2*p] ∧ Indecomposable (K.entry i)
  real : (∀ i x, conj (F.entry i x)=F.entry i x) → ∀ i x, conj (K.entry i x)=K.entry i x
  unary : ∀ {B : Type} [Fintype B] [Unique B] (G : Diagram K B), G.eval=0
  loop : ∀ {B : Type} [Fintype B] (G : Diagram K B)
    (v : Fin G.vertices), G.graph.label v≠none →
    ∀ (a b : Fin (K.degree (G.graph.label v))) (u : Fin G.edges),
    G.graph.pin ⟨v,a⟩=.inl (u,false) → G.graph.pin ⟨v,b⟩=.inl (u,true) → G.eval=0
  lift : ∀ G : Instance F, ∃ (H : Instance K) (c : ℕ), H.size ≤ price p*G.size ∧ c ≤ H.size ∧
    Holant.partition G=Holant.partition H/(2:ℂ)^c
  lower : ∀ G : Instance K, Holant.partition G=0 ∨ ∃ (H : Instance F) (n c : ℕ),
    H.size ≤ G.size ∧ n+c ≤ G.size ∧
      Holant.partition G=(Fintype.card Q : ℂ)^n * ((2:ℂ)^c * Holant.partition H)

theorem presentation (h : ∀ i, F.entry i≠0) (a : 1<p) (k : Odd p)
    (b : 2*Fintype.card D+2 ≤ Fintype.card Q) :
    Presentation F p (target F p (coordinates b)) := by
  have i : 0<p := Nat.lt_trans Nat.zero_lt_one a
  let e := coordinates b
  exact ⟨cardinal F p e,designated F p e i k h,preserves_real F p e,
    fun G => unary F p e a G,fun G => SignLayer.self_loop e (menu F p) G,
    forward F p e i,backward F p e⟩

end Holant.Framework.OddLift
