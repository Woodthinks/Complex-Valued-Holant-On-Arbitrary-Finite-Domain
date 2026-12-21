import Framework.PathNetwork

/-! A two-path output always passes the directed test. This also covers singular transfers and zero scalar factors. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Paths.Tile
open Structure Matrix

variable {D : Type} [Fintype D] [DecidableEq D] {S : Family D}

theorem four {f : Tensor D 4} (h : Tile S Set.univ f) (r : Reversible S) :
    Pairing f := by
  obtain ⟨b,C,M,g,d,u,v,m,_,p,e⟩ := h.peel r (Set.mem_univ 0)
  refine (pairing_four_iff _).mpr ⟨{0,b},Finset.card_pair d,fun x => M (x 0) (x b),g,?_,?_,e⟩
  · intro x y a
    exact congrArg₂ M (a 0 (by simp)) (a b (by simp))
  intro x y a
  exact p.unchanged fun i n => a i (by simp [show i≠0 by rintro rfl;contradiction,
    show i≠b by rintro rfl;contradiction])

theorem passes [Nonempty D] {T : Four D} (h : Tile S Set.univ T) (r : Reversible S) :
    Directed.PassesBase T :=
  BinaryFactors.passes_pairing ((h.change Directed.order.symm).four r)

theorem fourPairs {M N : Matrix D D ℂ} (m : M ∈ S) (n : N ∈ S) :
    Tile S Set.univ (fun x : Fin 4 → D => M (x 0) (x 1)*N (x 2) (x 3)) := by
  rw [show (Set.univ : Set (Fin 4)) = insert 0 (insert 1 {2,3}) by ext i; fin_cases i <;> simp]
  exact link (by decide) (by decide) (by decide) m (pair (by decide) n)

end Holant.Framework.Paths.Tile
