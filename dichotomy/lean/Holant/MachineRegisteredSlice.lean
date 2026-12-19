import Holant.MachineRegisteredFactorization

/-! A live reference coefficient turns each retained-pair line into an
actual slice of the registered row. The slice is defined over the same
coefficient ring as that row. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Pauli.Change.Ready.Retained
open Bundle Matrix Channel
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {f : Config D → ℂ} {h : Ready f} {s : Finset I} (r : h.Retained s)
  (p : h.Taken s)

theorem keptEnd_distinct : r.keptEnd p false ≠ r.keptEnd p true := by
  intro e
  have ht : h.tip p.val false = h.tip p.val true := congrArg Subtype.val e
  exact Bool.false_ne_true (h.tips ht).2

def keptUpdate (x : Slice D s) (a : D (r.keptEnd p false).val) (b : D (r.keptEnd p true).val) : Slice D s :=
  Function.update (Function.update x (r.keptEnd p false) a) (r.keptEnd p true) b

def keptSlice {R : Type} (row : Slice D s → R) (x : Slice D s) :
    Matrix (D p.val.val.1) (D p.val.val.2) R :=
  fun a b => row (r.keptUpdate p x a b)

theorem keptUpdate_unchanged (x : Slice D s) (a : D (r.keptEnd p false).val) (b : D (r.keptEnd p true).val)
    (i : s) (hi : ∀ d, i ≠ r.keptEnd p d) : r.keptUpdate p x a b i = x i := by
  rw [keptUpdate,Function.update_of_ne (hi true),Function.update_of_ne (hi false)]

theorem keptUpdate_first (x : Slice D s) (a : D (r.keptEnd p false).val) (b : D (r.keptEnd p true).val) :
    r.keptUpdate p x a b (r.keptEnd p false) = a := by
  rw [keptUpdate,Function.update_of_ne (r.keptEnd_distinct p),Function.update_self]

theorem keptUpdate_last (x : Slice D s) (a : D (r.keptEnd p false).val) (b : D (r.keptEnd p true).val) :
    r.keptUpdate p x a b (r.keptEnd p true) = b := by
  rw [keptUpdate,Function.update_self]

theorem keptSlice_reference {R : Type} (row : Slice D s → R) (x : Slice D s) :
    r.keptSlice p row x (x (r.keptEnd p false)) (x (r.keptEnd p true)) = row x := by
  unfold keptSlice keptUpdate
  rw [Function.update_eq_self,Function.update_eq_self]

theorem keptSlice_live_map {R K : Type} [Semiring R] [Semiring K] (reduce : R →+* K)
    (row : Slice D s → R) (base : Slice D s) (live : reduce (row base) ≠ 0) :
    (r.keptSlice p row base).map reduce ≠ 0 := by
  intro e
  have h₀ := congrArg reduce (r.keptSlice_reference p row base)
  have h₁ := congrFun (congrFun e (base (r.keptEnd p false))) (base (r.keptEnd p true))
  exact live (h₀.symm.trans h₁)

variable [∀ i, DecidableEq (D i)] (Q : h.Family) (z : Config D) (F : ∀ i, Op (D i))

theorem keptSlice_proportional (row : Slice D s → ℂ) (x : Slice D s)
    {c : ℂ} (shape : row = c • (sliceFrame s F *ᵥ r.registered Q z)) (live : row x ≠ 0) :
    ∃ b : ℂ, b ≠ 0 ∧ r.keptSlice p row x = b • moved Q F p.val := by
  have he (u : Slice D s) : row u = c * (sliceFrame s F *ᵥ r.registered Q z) u := congrFun shape u
  have hk : r.keptFactor Q F x p ≠ 0 := by
    have hr : (sliceFrame s F *ᵥ r.registered Q z) x ≠ 0 := right_ne_zero_of_mul (he x ▸ live)
    rw [r.rotated_registered Q z F x] at hr
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hr) p (Finset.mem_univ p)
  refine ⟨row x / r.keptFactor Q F x p,div_ne_zero live hk,?_⟩
  ext a b
  let y := r.keptUpdate p x a b
  have cut := congrArg (c * ·) (r.rotated_registered_cut Q z F p y x (r.keptUpdate_unchanged p x a b))
  simp only [← mul_assoc,← he] at cut
  have hy : r.keptFactor Q F y p = moved Q F p.val a b :=
    congrArg₂ (moved Q F p.val) (r.keptUpdate_first p x a b) (r.keptUpdate_last p x a b)
  change row y = row x / r.keptFactor Q F x p * moved Q F p.val a b
  rw [div_mul_eq_mul_div,eq_div_iff hk,← hy]
  exact cut

theorem keptSlice_source {R : Type} [Semiring R] (source : R →+* ℂ) (row : Slice D s → R)
    {c : ℂ} (shape : source ∘ row = c • (sliceFrame s F *ᵥ r.registered Q z))
    (base : Slice D s) (live : source (row base) ≠ 0) :
    ∃ d : ℂ, d ≠ 0 ∧ (r.keptSlice p row base).map source = d • moved Q F p.val :=
  r.keptSlice_proportional p Q z F (source ∘ row) base shape live

theorem keptSlice_cut_reduce {R K : Type} [CommRing R] [Field K] (source : R →+* ℂ)
    (faithful : Function.Injective source) (reduce : R →+* K) (row : Slice D s → R)
    {c : ℂ} (shape : source ∘ row = c • (sliceFrame s F *ᵥ r.registered Q z))
    (base : Slice D s) (live : source (row base) ≠ 0)
    (x y : Slice D s) (same : ∀ i : s, (∀ b, i ≠ r.keptEnd p b) → x i = y i) :
    let M := (r.keptSlice p row base).map reduce
    reduce (row x) * M (y (r.keptEnd p false)) (y (r.keptEnd p true)) =
      reduce (row y) * M (x (r.keptEnd p false)) (x (r.keptEnd p true)) := by
  obtain ⟨d,_,hd⟩ := r.keptSlice_proportional p Q z F (source ∘ row) base shape live
  let M := r.keptSlice p row base
  let rot := sliceFrame s F *ᵥ r.registered Q z
  have hs (a : Slice D s) : source (row a) = c * rot a := congrFun shape a
  have hm (a : Slice D s) : source (M (a (r.keptEnd p false)) (a (r.keptEnd p true))) =
      d * r.keptFactor Q F a p :=
    congrArg (fun B => B (a (r.keptEnd p false)) (a (r.keptEnd p true))) hd
  have e : row x * M (y (r.keptEnd p false)) (y (r.keptEnd p true)) =
      row y * M (x (r.keptEnd p false)) (x (r.keptEnd p true)) := by
    apply faithful
    rw [map_mul,map_mul,hs x,hs y,hm x,hm y]
    calc
      _ = (c*d) * (rot x * r.keptFactor Q F y p) := mul_mul_mul_comm _ _ _ _
      _ = (c*d) * (rot y * r.keptFactor Q F x p) :=
        congrArg ((c*d) * ·) (r.rotated_registered_cut Q z F p x y same)
      _ = _ := (mul_mul_mul_comm _ _ _ _).symm
  change reduce (row x) * reduce (M (y (r.keptEnd p false)) (y (r.keptEnd p true))) =
    reduce (row y) * reduce (M (x (r.keptEnd p false)) (x (r.keptEnd p true)))
  simpa only [map_mul] using congrArg reduce e

end Holant.Pauli.Change.Ready.Retained
