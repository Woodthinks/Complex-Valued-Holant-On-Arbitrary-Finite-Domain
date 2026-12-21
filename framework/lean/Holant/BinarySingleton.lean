import Holant.BinaryFactors

/-! A unary factor on one end of a loop can be moved to its other end:
the two ends see the same multiset of sheet labels. Summing out that
loop leaves a binary table on the other loop. -/

set_option autoImplicit false
noncomputable section
namespace Holant.BinaryFactors

variable {D : Type}

/-- Write the two arguments of loop `l` first. -/
private def atLoop (l : Bool) (a b c d : D) (p : Port) : D :=
  if p.1 = l then (if p.2 then b else a) else (if p.2 then d else c)

private theorem off_end (l r : Bool) (a b c d : D) (p : Port) (hp : p ≠ (l,r)) :
    atLoop l a b c d p =
      atLoop l (if r then a else b) (if r then a else b) c d p := by
  rcases p with ⟨i,j⟩
  by_cases hi : i = l
  · subst i
    cases r <;> cases j <;> simp [atLoop] at hp ⊢
  · simp [atLoop,hi]

private theorem unary_factor (l r : Bool) (T : Four D)
    (split : Structure.Splits (ordered T) {Directed.order.symm (l,r)}) :
    ∃ (u : D → ℂ) (v : D → D → D → ℂ), ∀ a b c d,
      T (atLoop l a b c d) = u (if r then b else a) * v (if r then a else b) c d := by
  obtain ⟨g,h,hg,hh,he⟩ := split
  refine ⟨fun a => g (fun _ => a),fun b c d => h (atLoop l b b c d ∘ Directed.order),?_⟩
  intro a b c d
  have eh : ordered T (atLoop l a b c d ∘ Directed.order) = T (atLoop l a b c d) :=
    congrArg T (funext fun p => congrArg (atLoop l a b c d) (Directed.order.apply_symm_apply p))
  rw [← eh,he]
  apply congrArg₂ (· * ·)
  · apply hg
    intro i hi
    rw [Finset.mem_singleton.mp hi]
    simp [atLoop]
  · apply hh
    intro i hi
    apply off_end l r
    intro e
    exact Finset.mem_compl.mp hi (Finset.mem_singleton.mpr
      ((Directed.order.symm_apply_apply i).symm.trans (congrArg Directed.order.symm e)))

variable [Fintype D]

private theorem value_by_loop (l : Bool) (T : Four D) (s : Cover) :
    s.value T = ∑ b : Fin s.n → D, ∑ a : Fin s.n → D,
      ∏ j, T (atLoop l (a j) (a (s.perm l j)) (b j) (b (s.perm (!l) j))) := by
  cases l <;> unfold Cover.value
  case' false => rw [Finset.sum_comm]
  all_goals
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.prod_congr rfl fun _ _ => ?_
    apply congrArg T
    funext p
    rcases p with ⟨_|_,_|_⟩ <;> rfl

private theorem sum_loop (l r : Bool) (T : Four D)
    (split : Structure.Splits (ordered T) {Directed.order.symm (l,r)})
    {n : ℕ} (π : Equiv.Perm (Fin n)) (c d : Fin n → D) :
    (∑ a : Fin n → D, ∏ j, T (atLoop l (a j) (a (π j)) (c j) (d j))) =
      ∏ j, ∑ z : D, T (atLoop l z z (c j) (d j)) := by
  obtain ⟨u,v,h⟩ := unary_factor l r T split
  rw [Fintype.prod_sum]
  let τ := if r then Equiv.refl (Fin n) else π
  apply Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl D))
  intro a
  change _ = ∏ j, T (atLoop l (a (τ j)) (a (τ j)) (c j) (d j))
  have move : (∏ j, u (a (π j))) = ∏ j, u (a j) := Equiv.prod_comp π (fun j => u (a j))
  cases r <;> simp [τ,h,Finset.prod_mul_distrib,move]

variable [DecidableEq D]

private def replaceLoop (l : Bool) (z : D) (M : D → D → ℂ) : Four D := fun x =>
  (if x (l,false) = z then 1 else 0) * M (x (!l,false)) (x (!l,true))

omit [Fintype D] in
private theorem replaceLoop_pairing (l : Bool) (z : D) (M : D → D → ℂ) :
    Structure.Pairing (ordered (replaceLoop l z M)) := by
  let s : Finset (Fin 4) := {Directed.order.symm (l,false), Directed.order.symm (l,true)}
  refine (Structure.pairing_four_iff _).mpr ⟨s,?_,
    fun x => if x (Directed.order.symm (l,false)) = z then 1 else 0,
    fun x => M (x (Directed.order.symm (!l,false))) (x (Directed.order.symm (!l,true))),
    ?_,?_,fun _ => rfl⟩
  · unfold s
    cases l <;> decide
  · intro x y h
    exact congrArg (fun a => if a = z then (1 : ℂ) else 0)
      (h (Directed.order.symm (l,false)) (by simp [s]))
  · intro x y h
    have mem (i : Bool) : Directed.order.symm (!l,i) ∈ sᶜ := by
      unfold s
      cases l <;> cases i <;> decide
    exact congrArg₂ M (h _ (mem false)) (h _ (mem true))

private theorem sum_replacement (l : Bool) (z : D) (M : D → D → ℂ)
    {n : ℕ} (π : Equiv.Perm (Fin n)) (c d : Fin n → D) :
    (∑ a : Fin n → D, ∏ j, replaceLoop l z M (atLoop l (a j) (a (π j)) (c j) (d j))) =
      ∏ j, M (c j) (d j) := by
  let f := fun j (x : D) => (if x = z then 1 else 0) * M (c j) (d j)
  calc
    _ = ∑ a : Fin n → D, ∏ j, f j (a j) := by cases l <;> rfl
    _ = _ := by rw [← Fintype.prod_sum f]; simp [f,ite_mul]

theorem paired_values_of_singleton [Nonempty D] (T : Four D) (s : Finset (Fin 4))
    (hs : s.card = 1) (split : Structure.Splits (ordered T) s) :
    ∃ U : Four D, Structure.Pairing (ordered U) ∧ ∀ c : Cover, c.value T = c.value U := by
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
  obtain ⟨⟨l,r⟩,rfl⟩ := Directed.order.symm.surjective i
  let z := Classical.choice ‹Nonempty D›
  let M := fun c d => ∑ a : D, T (atLoop l a a c d)
  refine ⟨replaceLoop l z M,replaceLoop_pairing l z M,fun s => ?_⟩
  rw [value_by_loop l T,value_by_loop l (replaceLoop l z M)]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact (sum_loop l r T split (s.perm l) b (fun j => b (s.perm (!l) j))).trans
    (sum_replacement l z M (s.perm l) b (fun j => b (s.perm (!l) j))).symm

end Holant.BinaryFactors
