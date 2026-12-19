import Holant.ClassicalAux

/-!
# Physical blocks, registered lines and auxiliary labels

The three lists of coordinates have different roles. The first two are
summed exactly once. The last list is existentially quantified and never
contributes a weight, including in positive characteristic.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions
open Learning (Catalog)

attribute [local instance] tupleSort Family.tupleEq

variable {I J H K : Type} {E : I → Type} [Field K]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]

theorem sum_section {X : Type} [Fintype X] (f : Row E → K) (x : Row E) (is : List I)
    (hn : is.Nodup) (put : X → Row E) (get : Row E → X)
    (out : ∀ u i, i ∉ is → put u i = x i)
    (hp : ∀ u, get (put u) = u)
    (hg : ∀ y, (∀ i, i ∉ is → y i = x i) → put (get y) = y) :
    eliminate f is x = ∑ u, f (put u) := by
  rw [eliminate_fiber _ _ hn]
  symm
  apply Finset.sum_bij (fun u _ => put u)
  · exact fun u _ => mem_fiber.mpr (out u)
  · intro a _ b _ e
    exact (hp a).symm.trans ((congrArg get e).trans (hp b))
  · exact fun y hy => ⟨get y,Finset.mem_univ _,hg y (mem_fiber.mp hy)⟩
  exact fun _ _ => rfl

namespace Layout

variable {σ : Type} {D : σ → Type} [∀ t, Fintype (D t)] [∀ t, DecidableEq (D t)]
  {s : I → σ} {t : J → σ} {u : H → σ}
  [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]

def sorts (s : I → σ) (t : J → σ) (u : H → σ) : I ⊕ J ⊕ H → σ :=
  Sum.elim s (Sum.elim t u)

abbrev States (D : σ → Type) (s : I → σ) (t : J → σ) (u : H → σ) :=
  Tuple D (sorts s t u)

def physical (y : States D s t u) : Tuple D s := fst y

def lines (y : States D s t u) : Tuple D t := fst (snd y)

def aux (y : States D s t u) : Tuple D u := snd (snd y)

def labels (c : Tuple D s) (r : Tuple D t) (a : Tuple D u) : States D s t u :=
  pair c (pair r a)

def blocks (l : List I) : List (I ⊕ J ⊕ H) := l.dedup.map Sum.inl

def wires (l : List J) : List (I ⊕ J ⊕ H) := l.dedup.map (Sum.inr ∘ Sum.inl)

def extras (l : List H) : Finset (I ⊕ J ⊕ H) :=
  (l.map (Sum.inr ∘ Sum.inr)).toFinset

variable (x : States D s t u) (f : States D s t u → K)

theorem sum_blocks {l : List I} (h : ∀ i, i ∈ l) :
    eliminate f (blocks l) x = ∑ c : Tuple D s, f (labels c (lines x) (aux x)) := by
  refine sum_section _ _ _ ((List.nodup_dedup _).map Sum.inl_injective)
    (fun c => labels c (lines x) (aux x)) physical ?_ (fun _ => rfl) ?_
  · rintro c (i|j|k) hn
    · simp [h i] at hn
    · rfl
    · rfl
  · intro y hy
    funext i
    rcases i with i|j|k
    · rfl
    · exact (hy (.inr (.inl j)) (by simp)).symm
    · exact (hy (.inr (.inr k)) (by simp)).symm

theorem sum_wires {l : List J} (h : ∀ i, i ∈ l) :
    eliminate f (wires l) x = ∑ r : Tuple D t, f (labels (physical x) r (aux x)) := by
  refine sum_section _ _ _ ((List.nodup_dedup _).map (Sum.inr_injective.comp Sum.inl_injective))
    (fun r => labels (physical x) r (aux x)) lines ?_ (fun _ => rfl) ?_
  · rintro r (i|j|k) hn
    · rfl
    · simp [h j] at hn
    · rfl
  · intro y hy
    funext i
    rcases i with i|j|k
    · exact (hy (.inl i) (by simp)).symm
    · rfl
    · exact (hy (.inr (.inr k)) (by simp)).symm

omit [Fintype I] [Fintype J] [Fintype H] [∀ t, Fintype (D t)] [∀ t, DecidableEq (D t)] in
theorem forget_iff {l : List H} (h : ∀ i, i ∈ l) (q : States D s t u → Prop) :
    (∃ y, q y ∧ ∀ i ∉ extras l, x i = y i) ↔
      ∃ a, q (labels (physical x) (lines x) a) := by
  constructor
  · rintro ⟨y,hy,he⟩
    have e : labels (physical x) (lines x) (aux y) = y := by
      funext i
      rcases i with i|j|k
      · exact he (.inl i) (by simp [extras])
      · exact he (.inr (.inl j)) (by simp [extras])
      · rfl
    exact ⟨aux y, e.symm ▸ hy⟩
  · rintro ⟨a,ha⟩
    refine ⟨_,ha,?_⟩
    rintro (i|j|k) hn
    · rfl
    · rfl
    simp [extras,h k] at hn

variable [DecidableEq K] {A : Type} [CommRing A] [IsDomain A]
  [Fintype K] [Fintype σ] {p : ℕ} [CharP K p]
  {n r : ℕ}

def evaluate (L : Catalog (D ∘ sorts s t u)) (d : ℕ) (z : States D s t u)
    (cs : Fin n → Constraint (D ∘ sorts s t u))
    (a : Tuple D s → Tuple D t → K) (wl : List J)
    (bs : Fin r → Constraint (D ∘ sorts s t u)) (al : List H)
    (g : Tuple D s → K) (bl : List I) : K :=
  withAux L d z cs (fun y => a (physical y) (lines y)) (wires wl)
    bs (extras al) (fun y => g (physical y)) (blocks bl)

theorem evaluate_correct (C : Family D) (φ : A →+* ℂ) (ρ : A →+* K)
    (hφ : Function.Injective φ) (hp : ∀ b, Fintype.card (D b) < p) (ν : RowTestSupply ρ)
    (L : Catalog (D ∘ sorts s t u)) {d : ℕ} (hd : ∀ b, Fintype.card (D b) ≤ d+1)
    (z : States D s t u) {cs : Fin n → Constraint (D ∘ sorts s t u)}
    {bs : Fin r → Constraint (D ∘ sorts s t u)}
    {a : Tuple D s → Tuple D t → K} {g : Tuple D s → K}
    {wl : List J} {bl : List I} {al : List H}
    (hw : ∀ i, i ∈ wl) (hb : ∀ i, i ∈ bl) (ha : ∀ i, i ∈ al)
    (hcs : ∀ i, C.Valid φ ρ (sorts s t u) (cs i))
    (hbs : ∀ i, C.Valid φ ρ (sorts s t u) (bs i))
    (hf : C.residue φ ρ (sorts s t u) (fun y => a (physical y) (lines y)))
    (hg : C.residue φ ρ (sorts s t u) (fun y => g (physical y)))
    (hs : ∀ y, a (physical y) (lines y) ≠ 0 ↔ ∀ i, (cs i).test y = true)
    (he : ∀ c l, g c ≠ 0 ↔ (∑ j, a c j) ≠ 0 ∧
      ∃ w, ∀ i, (bs i).test (labels c l w) = true) :
    evaluate L d z cs a wl bs al g bl = ∑ c, g c := by
  have h : ∀ x : States D s t u, g (physical x) ≠ 0 ↔ ∃ y : States D s t u,
      (eliminate (fun y => a (physical y) (lines y)) (wires wl) y ≠ 0 ∧
        ∀ i, (bs i).test y = true) ∧ ∀ i ∉ extras al, x i = y i := by
    intro y
    rw [forget_iff y ha,he _ (lines y),← exists_and_left]
    apply exists_congr
    intro w
    rw [sum_wires _ _ hw]
    rfl
  exact (C.withAux_correct φ ρ hφ hp ν L (fun i => hd _) (z := z)
    hcs hf hs _ hbs hg _ h _).trans (sum_blocks z _ hb)

end Layout

end Holant.ClassicalSum

