import Framework.CubeBoundary
import Framework.Arity

/-! Attainment of eight on every finite state type of size at least two.
The construction includes just one real eight-ary label. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Framework.BinaryCode
open Structure Ports BinaryFactors
open scoped ComplexConjugate
variable {D V E B : Type} [DecidableEq D] (e : K ↪ D)
variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype B] [Fintype D]
variable (G : Wiring (alphabet e).degree V E B) [DecidableEq B] {i j : B}

theorem pair_cut (n : i ≠ j) (z : bits {i,j} ∈ boundary G (codes e)) :
    Sep (G.eval (alphabet e).table) {i,j} := by
  apply sep_of_replace
  intro x y a b
  have q (p : Equiv.Perm D) (v : p (y i)=x i) :
      paste {i,j} x y=act p (bits {i,j}) y := by
    funext k
    rw [act_bits,paste]
    by_cases m : k ∈ ({i,j} : Finset B)
    · rw [ite_eq_left m,ite_eq_left m]
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl
      · exact v.symm
      rw [← same e G n z a,← same e G n z b,v]
    rw [ite_eq_right m,ite_eq_right m]
  by_cases nx : x i ∈ Set.range e
  · by_cases ny : y i ∈ Set.range e
    · by_cases k : y i=x i
      · rw [q (Equiv.refl D) k]
        have m : act (Equiv.refl D) (bits {i,j}) y=y := by
          funext v; simp [act_apply]
        rw [m]
      obtain ⟨u,hu⟩ := nx
      obtain ⟨v,hv⟩ := ny
      have r : flip e (y i) = x i := by
        rw [← hv,← hu]
        rw [← hv,← hu] at k
        rcases bit u with rfl|rfl <;> rcases bit v with rfl|rfl <;>
          simp_all only [flip,Equiv.swap_apply_left,Equiv.swap_apply_right,ne_eq,not_true_eq_false]
      obtain ⟨t,l⟩ := (member G _).mp z
      rw [q _ r]
      exact symmetry G _ _ (u := t) (fun v => local_symm e _ (l v) _ (.inl rfl)) y
    · rw [q (Equiv.swap (y i) (x i)) (Equiv.swap_apply_left _ _)]
      exact change_outer e G n z b ny _ _
  rw [q (Equiv.swap (y i) (x i)) (Equiv.swap_apply_left _ _)]
  exact change_outer e G n z a nx _ _

theorem low {n : ℕ} (g : Diagram (alphabet e) (Fin n)) (h : Even n) (b : n<8) :
    Pairing g.eval := by
  apply (pairing h).mpr
  intro i hi
  have u := dual_boundary g.graph _ (dual_codes e)
  have c : (Finset.univ : Finset (Fin n)).card ≤ 6 := by
    rw [Finset.card_univ,Fintype.card_fin]
    obtain ⟨k,r⟩ := h
    omega
  obtain ⟨j,_,ne,t⟩ := u.short _ hi c (fun x m => by
    rw [show mask Finset.univ x=x by ext; simp [mask]];exact m)
  exact ⟨{i,j},Finset.subset_univ _,by simp,by simp [ne],pair_cut e _ ne t⟩

theorem first : First (alphabet e) (some 8) := by
  let i : Fin (alphabet e).count := ⟨0,Nat.zero_lt_one⟩
  have bad : ¬Pairing (indicator e) := fun p =>
    (factored_of_pairing p).not_indecomposable (by decide) (connected e)
  obtain ⟨b,h,t⟩ := least_le_input (alphabet e) i (show Even 8 from ⟨4,rfl⟩) (connected e).1 bad
  have g : 8 ≤ b := by
    by_contra! l
    obtain ⟨_,ev,G,_,r⟩ := h.1
    exact r (low e G ev l)
  exact le_antisymm g (show b≤8 from t) ▸ (show First (alphabet e) (some b) from h)

theorem sharpness (D : Type) [Fintype D] [DecidableEq D] (size : 2 ≤ Fintype.card D) :
    ∃ F : Alphabet D, (∀ i x, conj (F.entry i x)=F.entry i x) ∧
      First F (some 8) ∧ InColumn F .H := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card K ≤ Fintype.card D by simpa [K] using size)
  exact ⟨alphabet e,real e,first e,8,by decide,first e⟩

end Holant.Framework.BinaryCode
