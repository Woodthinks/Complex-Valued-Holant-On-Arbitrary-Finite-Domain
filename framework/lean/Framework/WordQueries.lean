import Framework.QueryContext

/-! Every point of the ordinary unit cone has a simultaneous query formula at every multiplicity. All query diagrams are ordinary. The number of samples and the maximum word length use the same binomial bound. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Query
open Interpolation

variable {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]

theorem word_sample {X A : Type} [Fintype X] [DecidableEq X]
    (f : A → Mat X) (n : ℕ) :
    ∃ s : Finset (List A), s.card ≤ bound X n ∧ (∀ w ∈ s, w.length ≤ bound X n) ∧
      ∀ M : Mat X, tab M ∈ cone (Set.range (fun w => tab (word f w))) → ∃ c : s → ℂ,
        ∀ L : Module.Dual ℂ ((Fin n → X × X) → ℂ),
          L (power n (tab M))=∑ i, c i * L (power n (tab (word f i.val))) := by
  obtain ⟨s,h,k,e⟩ :=
    Interpolate.short_sample (fun i => liftLeft X (f i)) (tab (1 : Mat X)) n
  have w : run (fun i => liftLeft X (f i)) (tab (1 : Mat X))=
      fun x => tab (word f x) := funext (row f)
  rw [w] at e
  rw [Fintype.card_prod,← sq] at h k
  exact ⟨s,h,k,fun M t => e _ t⟩

theorem bounded (F : Alphabet D) (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ (J : Type) (_ : Fintype J) (f : J → Cut.Open F ι) (I : Cut.Open F ι) (N : ℕ),
      (∀ i, IsUnit (Cut.transfer (f i))) ∧ Cut.transfer I=1 ∧
      ∀ n : ℕ, ∃ s : Finset (List J), s.card ≤ bound (ι → D) n ∧
        (∀ w ∈ s, w.length ≤ bound (ι → D) n) ∧
        (∀ w ∈ s, IsUnit (Cut.transfer (serial f I w))) ∧
        (∀ w ∈ s, ∀ {A : Type} (C : Context F ι n A),
          (fill n (serial f I w) C).vertices ≤ C.vertices+n*((bound (ι → D) n+1)*N)) ∧
        ∀ M ∈ Rows.boundary (Cut.transfers F ι), ∃ c : s → ℂ,
          ∀ {A : Type} (C : Context F ι n A) (x : A → D),
            result C M x=∑ i, c i * (fill n (serial f I i.val) C).eval x := by
  obtain ⟨J,a,f,h,e⟩ := generators ι F
  obtain ⟨I,u⟩ := Cut.identity F ι
  let N := I.vertices + Finset.univ.sup (fun i => (f i).vertices)
  have k : ∀ i, (f i).vertices ≤ N :=
    fun i => (Finset.le_sup (f := fun j => (f j).vertices) (Finset.mem_univ i)).trans
      (Nat.le_add_left _ _)
  refine ⟨J,a,f,I,N,h,u,fun n => ?_⟩
  obtain ⟨s,t,l,b⟩ := word_sample (Cut.transfer ∘ f) n
  refine ⟨s,t,l,?_,?_,?_⟩
  · intro w _
    rw [serial_transfer f I u]
    exact (show word (Cut.transfer ∘ f) w ∈ Rows.units (Cut.transfers F ι) from
      legal (f := Cut.transfer ∘ f) (S := Rows.units (Cut.transfers F ι)) (fun j => ⟨⟨f j,rfl⟩,h j⟩) w).2
  · intro w m A C
    rw [fill_size]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left n
      ((serial_size f I N k (Nat.le_add_right _ _) w).trans
        (Nat.mul_le_mul_right N (Nat.add_le_add_right (l _ m) 1)))) _
  intro M p
  obtain ⟨c,g⟩ := b M (e.subset p)
  refine ⟨c,fun C x => ?_⟩
  rw [← read,g]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagram,serial_transfer f I u,read]

end Holant.Framework.Query
