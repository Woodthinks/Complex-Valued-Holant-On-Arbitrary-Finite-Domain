import Framework.PortCone
import Framework.Eight
import Framework.Partition

/-! The first failure in the structural classification for real or
conjugate-closed languages, including conjugation in the scalar cone. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
noncomputable section
namespace Holant.Framework.Ports
open Structure Holant.Interpolation
open scoped ComplexConjugate
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
variable {F : Alphabet D} {n : ℕ}

theorem ordinary_eight (G H : Diagram F (Fin n)) (h : Even n)
    (bad : ¬ Pairing G.eval) (c : ℂ) (hc : c ≠ 0) (e : ∀ x, H.eval x = c * conj (G.eval x)) :
    ∃ k : ℕ, (k=4 ∨ k=6 ∨ k=8) ∧ ∃ K : Diagram F (Fin k),
      K.vertices ≤ 2*(G.vertices+H.vertices) ∧ K.eval ≠ 0 ∧ ¬ Pairing K.eval := by
  have g := Realizes.start (f := G.eval) G 1 one_ne_zero (by simp)
  have z := Realizes.start (f := starTable G.eval) H c hc e
  rcases eight (mt (pairing h).mpr bad) with ⟨s,a,b,t⟩|⟨s,p,ps,d,t⟩
  · have w := g.reduce z (Finset.subset_univ s)
    obtain ⟨K,m,e,q⟩ := w.witness (by simp) t
    exact ⟨_,by rw [card_both]; omega,K,by omega,e,q⟩
  · have w := g.reduce z (Finset.subset_univ s)
    obtain ⟨K,m,e,q⟩ := (w.reduce w.flip ps).witness (by simp) t
    exact ⟨_,by rw [card_both,d]; decide,K,by omega,e,q⟩

def Conjugates (F : Alphabet D) : Prop :=
  ∀ {n : ℕ}, Even n → ∀ G : Diagram F (Fin n),
    starTable G.eval ∈ cone (Set.range (Diagram.eval (F := F) (B := Fin n)))

theorem cone_eight (h : Witness F n) (conjF : Conjugates F) :
    ∃ k, (k=4 ∨ k=6 ∨ k=8) ∧ Witness F k := by
  obtain ⟨_,ev,G,_,bad⟩ := h
  have g := InCone.start (F := F) (f := G.eval) (subset_cone _ (Set.mem_range_self G))
  have z := InCone.start (conjF ev G)
  rcases eight (mt (pairing ev).mpr bad) with ⟨s,a,b,t⟩|⟨s,p,ps,d,t⟩
  · exact ⟨(both s).card,by rw [card_both]; omega,
      (g.reduce z (Finset.subset_univ s)).witness (by rw [card_both]; omega) (by simp) t⟩
  · have w := g.reduce z (Finset.subset_univ s)
    exact ⟨(both p).card,by rw [card_both,d]; decide,
      (w.reduce w.mirror ps).witness (by simp [d]) (by simp) t⟩

theorem arity (hc : Conjugates F) {k : Option ℕ} (h : First F k) :
    k = none ∨ k = some 4 ∨ k = some 6 ∨ k = some 8 := by
  cases k with
  | none => exact .inl rfl
  | some n =>
    change LeastWitness F n at h
    obtain ⟨k,small,w⟩ := cone_eight h.1 hc
    have le := h.2 k w
    have ge := h.1.1
    obtain ⟨m,hm⟩ := h.1.2.1
    simp only [Option.some.injEq,reduceCtorEq,false_or]
    omega

omit [Nonempty D] in
theorem real_conjugates (real : ∀ i x, conj (F.entry i x) = F.entry i x) :
    Conjugates F := by
  intro k _ G
  have h (l : F.Label) (x : Fin (F.degree l) → D) : conj (F.table l x) = F.table l x := by
    cases l with
    | none => simp [Alphabet.table]
    | some i => exact real _ _
  have eq : starTable G.eval = G.eval := by
    funext x
    simp only [starTable,Diagram.eval,Wiring.eval,Wiring.term,map_sum,map_prod,h]
  rw [eq]
  exact subset_cone _ (Set.mem_range_self _)

theorem real_arity (real : ∀ i x, conj (F.entry i x) = F.entry i x)
    {k : Option ℕ} (h : First F k) :
    k = none ∨ k = some 4 ∨ k = some 6 ∨ k = some 8 :=
  arity (real_conjugates real) h

end Holant.Framework.Ports
