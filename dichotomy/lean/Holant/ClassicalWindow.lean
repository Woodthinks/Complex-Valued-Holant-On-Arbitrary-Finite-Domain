import Holant.ClassicalPure

/-!
# The filtered register at a minimal change

For every unpaired position of dimension greater than one we exhibit
the actual three bundles used in the first-change construction. Their
marginals supply the two product laws, full left dependence after the
change, and a filter on a full-support prefix.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Change

open Bundle

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {s : Finset I} {i j : I} {f : Config D → ℂ} {h : Ready f}

structure Window (h : Ready f) (j : I) where
  i : I
  s : Finset I
  ne : i ≠ j
  fresh : i ∉ s
  outside : j ∉ s
  dim : 1 < h.ranks.dim j
  same : h.ranks.dim i = h.ranks.dim j
  full : (reduced f (view D s)).PosDef
  early : h.ranks.independent j s
  pair : h.ranks.independent j {i}
  late : h.ranks.dependent j (insert i s)

theorem Ready.window (h : Ready f) (j : I) (hj : 1 < h.ranks.dim j)
    (unpaired : ∀ i, i ≠ j → h.ranks.rank {i,j} ≠ 1) :
    Nonempty (Window h j) := by
  obtain ⟨S,hjS,hS,⟨i,hi⟩,hmin⟩ := h.ranks.find j hj
  have hi' : i ∉ S.erase i := Finset.notMem_erase _ _
  have ne : i ≠ j := fun h => hjS (h ▸ hi)
  have h1 : h.ranks.independent j (S.erase i) := hmin _ (Finset.erase_ssubset hi)
  have h2 : h.ranks.dependent j (insert i (S.erase i)) := by rwa [Finset.insert_erase hi]
  obtain ⟨he,_,_⟩ := h.ranks.exchange hj hi' ne h1 h2
  exact ⟨⟨i,S.erase i,ne,hi',fun h => hjS (Finset.mem_of_mem_erase h),hj,he,
    h.minimal_full hjS hj hS hmin (Finset.erase_subset _ _),h1,
    (h.ranks.pair hj ne).resolve_right (fun h => unpaired i ne h.2),h2⟩⟩

namespace Window

variable (W : Window h j)

abbrev old := (view D W.s).add j W.outside

abbrev larger : Bundle D (insert W.i W.s) (Slice D W.s × D W.i) :=
  (view D W.s).pair (one D W.i) (by simp [W.fresh]) (by simp)

theorem valid : j ∉ insert W.i W.s := by simp [W.ne.symm,W.outside]

theorem disjoint : Disjoint (insert j W.s) {W.i} := by simp [W.ne,W.fresh]

theorem support : insert j (insert W.i W.s) = insert j W.s ∪ {W.i} := by
  ext i
  simp

def three : Bundle D (insert j (insert W.i W.s)) ((D j × Slice D W.s) × D W.i) :=
  W.old.pair (one D W.i) W.disjoint W.support

def density := reduced f W.three

theorem old_product :
    left W.density = reduced f (one D j) ⊗ₖ reduced f (view D W.s) := by
  have he := reduced_left f W.old (one D W.i) W.disjoint W.support
  exact he.trans (h.product _ W.outside W.dim W.early)

theorem neighbour_product :
    skip W.density = reduced f (one D j) ⊗ₖ reduced f (one D W.i) := by
  have hj : j ∉ ({W.i} : Finset I) := by simp [W.ne.symm]
  refine Eq.trans ?_ (h.product (one D W.i) hj W.dim W.pair)
  refine reduced_skip f _ (view D W.s) W.three (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · simp [W.outside,W.fresh]
  · ext x
    simp

theorem dependent : Function.Surjective (contraction (reassociate W.density)) := by
  have he : reassociate W.density = reduced f (W.larger.add j W.valid) :=
    reduced_reassociate f (W.larger.add j W.valid) W.three (fun _ => rfl)
  rw [he]
  exact h.surjective W.larger W.valid W.dim W.late

variable [∀ i, DecidableEq (D i)]

def matrix := positive W.density (root (reduced f (one D j))) (root (reduced f (view D W.s)))

def projection := register W.density (root (reduced f (one D j))) (root (reduced f (view D W.s)))

theorem filters :
    left W.density =
      (root (reduced f (one D j)) * root (reduced f (one D j))) ⊗ₖ
      (root (reduced f (view D W.s)) * root (reduced f (view D W.s))) := by
  rw [root_sq (h.full j).posSemidef,root_sq W.full.posSemidef,W.old_product]

theorem projective : pack W.projection ∈ Interpolation.hull (positivePowers W.matrix) :=
  register_hull _ _ _

theorem live : W.projection ≠ 0 :=
  register_live _ _ _ (root_pd (h.full j)).isUnit (root_pd W.full).isUnit W.filters

theorem extract
    (test : ∀ P : Op ((D j × D j) × (Slice D W.s × Slice D W.s)),
      pack P ∈ Interpolation.hull (positivePowers W.matrix) →
      P.PosSemidef → P ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ Matched (c • P)) :
    ∃ (c : ℂ) (N : Blocks (D j × D j) (Slice D W.s × Slice D W.s)) (_ : Zero (Fin N.n)),
      c ≠ 0 ∧ N.rho = c • W.projection ∧
      ∃ Q : Splitting (D j) (Fin N.n), ∀ i, Q.proj i = matrixProject (MatchedSpace.block N i) := by
  have hH := (root_pd (h.full j)).isUnit
  have hG := (root_pd W.full).isUnit
  obtain ⟨c,hc,hm⟩ := test W.projection W.projective (powerAt_pos (positive_psd W.density _ _) 0) W.live
  obtain ⟨N,z,he,Q,hq⟩ := splitting (register_communicates W.density _ _ hH hG hc) hm hH hG
    (by rw [root_sq W.full.posSemidef,reduced_trace f _ h.normalized]) W.filters
    (D := reduced f (one D W.i)) (by rw [root_sq (h.full j).posSemidef,W.neighbour_product])
    W.dependent
  exact ⟨c,N,z,hc,he,Q,hq⟩


end Window

end Change

end Holant.Pauli

