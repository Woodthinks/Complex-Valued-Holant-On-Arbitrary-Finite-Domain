import Holant.ClassicalAssembly

/-!
# Physical marginals of an available array

Starting with one paired copy of a pure tensor, a port permutation
and a single trace realize each of its marginals. Ordered controls
are consequently inherited for the specific minimal change chosen
by the rank argument.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed

namespace Assembly

variable {C D X Y I : Type} [Fintype I] [DecidableEq I]
  {B : I → Type} {s : Finset I} {j : I} (P : ∀ i, Placement C D (B i))

def config (x y : State (ports P Finset.univ) D) : Change.Config B :=
  fun i => (P i).view (fun c u => x c ⟨⟨i,Finset.mem_univ _⟩,u⟩)
    (fun c u => y c ⟨⟨i,Finset.mem_univ _⟩,u⟩)

def array (f : Change.Config B → ℂ) : Gate (ports P Finset.univ) D :=
  Matrix.of fun x y => f (config P x y) * star (f (config P y x))

variable [Fintype C] [DecidableEq C] [Fintype D] {A : Bundle C} {S : Set (Gate A D)}
  {f : Change.Config B → ℂ} {M : Change.Bundle B s X} {Q : Placement C D X}

def Available (S : Set (Gate A D)) (f : Change.Config B → ℂ) := OpenCone S _ (array P f)

variable {P}

namespace Layout

omit [Fintype C] [DecidableEq C] [Fintype D] in
theorem collected {T : Change.Bundle B Finset.univ X} (L : Layout P T Q)
    (x y : State Q.bundle D) :
    T.read (config P (Bundle.pull L.slots x) (Bundle.pull L.slots y)) = Q.view x y :=
  L.read x y _ (fun _ _ => rfl)

variable {N : Change.Bundle B sᶜ Y} {R : Placement C D Y}

theorem whole (L : Layout P M Q) (K : Layout P N R) (hf : Available P S f) :
    (Q.pair R).Allows S
      (vecMulVec (fun p => f ((M.split N rfl).symm p)) (star (fun p => f ((M.split N rfl).symm p)))) := by
  let H := L.pair K disjoint_compl_right (show (Finset.univ : Finset I) = s ∪ sᶜ by simp)
  have he (x y : State (Q.pair R).bundle D) :
      (M.split N rfl).symm ((Q.pair R).view x y) =
        config P (Bundle.pull H.slots x) (Bundle.pull H.slots y) := by
    apply (M.split N rfl).injective
    rw [Equiv.apply_symm_apply]
    exact (H.collected x y).symm
  have hm : (Q.pair R).encode
      (vecMulVec (fun p => f ((M.split N rfl).symm p)) (star (fun p => f ((M.split N rfl).symm p)))) =
      Bundle.relabel H.slots H.slots (array P f) := by
    ext x y
    change f ((M.split N rfl).symm ((Q.pair R).view x y)) *
      star (f ((M.split N rfl).symm ((Q.pair R).view y x))) = _
    rw [he,he]
    rfl
  rw [Placement.Allows,hm]
  exact OpenCone.relabel hf _ _

variable [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]

theorem marginal (L : Layout P M Q) (hf : Available P S f) :
    Q.Allows S (Change.reduced f M) := by
  have h := (L.whole (view P sᶜ) hf).left
  have he : Change.reduced f M = left
      (vecMulVec (fun p => f ((M.split (Change.Bundle.view B sᶜ) rfl).symm p))
        (star (fun p => f ((M.split (Change.Bundle.view B sᶜ) rfl).symm p)))) := by
    ext x y
    rw [Change.reduced_entry f M (Change.Bundle.view B sᶜ) rfl]
    rfl
  rwa [he]

end Layout

variable [DecidableEq D] [Nonempty D] [∀ i, Fintype (B i)]
    [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)]

theorem Available.unpaired (hf : Available P S f) (H : Physical S) (h : Change.Ready f)
    (hd : 1 < h.ranks.dim j) (hn : ∀ i, i ≠ j → h.ranks.rank {i,j} ≠ 1) :
    Registered S (P j) := by
  refine H.unpaired h hd hn ?_
  intro W
  refine ⟨space P W.s, P W.i, ?_⟩
  have L : Layout P W.old ((P j).pair (space P W.s)) :=
    (single P j).pair (view P W.s) (by simpa using W.outside) (by simp)
  exact (L.pair (single P W.i) W.disjoint W.support).marginal hf

end Assembly

end Holant.Pauli

