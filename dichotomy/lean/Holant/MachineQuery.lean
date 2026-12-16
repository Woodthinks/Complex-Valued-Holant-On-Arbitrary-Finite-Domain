import Holant.MachineBuilds

/-!
# Promise queries and tests

One legal query consumes its computed address, returns all scratch
stacks empty and prefixes the answer to the destination. Both the query
cost and the cost of moving the answer are charged. Tests are allowed
to prove their two bit cases and the empty case on restricted domains.
-/

set_option autoImplicit false

namespace Holant.Oracle

variable {ε : Bool} {ok : Answer → Prop}

namespace Program
variable {i j k : ℕ} {s : Store} {A : Answer}

/-- Move a word in its original order using a temporary stack. -/
def move (i j k : ℕ) : Program ε := (revTo i k).seq (revTo k j)

theorem move_run (_hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hi : s i = []) (hk : s k = []) (w : Word) :
    (move (ε := ε) i j k).Run A (s.put i w)
      (s.put j (w ++ s j)) (6*w.length + 2) := by
  have h₁ := revTo_aux (ε := ε) (A := A) hki.symm w s
  have h₂ := revTo_aux (ε := ε) (A := A) hkj w.reverse s
  have hs : s.put i [] = s := by rw [← hi,Store.same]
  have ht : s.put k [] = s := by rw [← hk,Store.same]
  rw [hs,hk,List.append_nil] at h₁
  rw [ht,List.reverse_reverse,List.length_reverse] at h₂
  rw [show 6*w.length+2 = 3*w.length+1+(3*w.length+1) by omega]
  exact h₁.seq h₂

/-- A query followed by a transfer to the destination stack. -/
theorem write_query {s : Store} (j k : ℕ) (hj : j < k) (hfr : Fresh s k) (w : Word) :
    ((query k).seq (move k j (k+1))).Run A (s.put k w)
      (s.put j (A w ++ s j)) ((A w).length+1 + (6*(A w).length+2)) := by
  have h := run_query (A := A) (s.put k w) k
  rw [Store.here,Store.put_put] at h
  exact h.seq (move_run (Nat.ne_of_gt hj) (by omega) (by omega) hfr.get hfr.succ.get _)

end Program

variable {X Y : Type} {enc f g : X → Word}

namespace Builds

/-- Compute an address on the input, then ask the oracle. Output
length is bounded as a function of the original input size. -/
theorem access (hf : Builds true ok enc f)
    (legal : ∀ A, ok A → ∀ x, A (f x) = g x)
    (size : PolyCost (fun x => (enc x).length) (fun x => (g x).length)) :
    Builds true ok enc g := by
  intro i j k hij hi hj
  obtain ⟨P,p,hp⟩ := hf i k (k+1) (by omega) (by omega) (by omega)
  obtain ⟨q,hq⟩ := size
  let b := ((Bound.const 7).times q).plus (.const 3)
  have hb (x : X) : 7 * (g x).length + 3 ≤ b.eval (enc x).length := by
    refine (Nat.add_le_add ?_ ?_).trans (Bound.le_plus _ _ _)
    · rw [Bound.eval_times,Bound.eval_const]
      exact Nat.mul_le_mul_left _ (hq x)
    · simp
  refine ⟨P.seq ((Program.query k).seq (.move k j (k+1))),p.plus b,fun x => ⟨?_,?_⟩⟩
  · exact (show (g x).length ≤ 7 * (g x).length + 3 by omega).trans
      ((hb x).trans (p.le_right b _))
  · intro A hA s hs hfr
    have first := (hp x).2 A hA s hs hfr.succ
    rw [hfr.get,List.append_nil] at first
    have second := Program.write_query (A := A) j k hj hfr (f x)
    rw [legal A hA x] at second
    refine (first.seq second.exec).mono ((Nat.add_le_add le_rfl ?_).trans (p.le_plus b _))
    exact (show _ ≤ 7 * (g x).length + 3 by omega).trans (hb x)

theorem query {code answer : Y → Word} (instanceOf : X → Y)
    (hf : Builds true (Matches code answer) enc (fun x => code (instanceOf x)))
    (size : PolyCost (fun x => (enc x).length) (fun x => (answer (instanceOf x)).length)) :
    Builds true (Matches code answer) enc (fun x => answer (instanceOf x)) :=
  hf.access (fun _ h x => h (instanceOf x)) size

/-- A predicate can be evaluated once with temporary storage, then each
selected branch starts from the original input. -/
theorem casesOn (hf : Builds ε ok enc f)
    (casesOf : ∀ b : Option Bool, Builds ε ok
      (fun x : {x // (f x).head? = b} => enc x.val)
      (fun x => g x.val)) : Builds ε ok enc g := by
  intro i j k hij hi hj
  obtain ⟨P,p,hp⟩ := hf i k (k+1) (by omega) (by omega) (by omega)
  choose Q q hq using fun b => casesOf b i j (k+1) hij (by omega) (by omega)
  let b := (q none).plus ((q (some false)).plus (q (some true)))
  have hqle (v : Option Bool) (n : ℕ) : (q v).eval n ≤ b.eval n := by
    rcases v with _|(_|_)
    · exact Bound.le_left _ _ _
    · exact (Bound.le_left _ _ _).trans (Bound.le_right _ _ _)
    · exact (Bound.le_right _ _ _).trans (Bound.le_right _ _ _)
  let e := ((Bound.const 3).times p).plus (.const 2)
  refine ⟨(P.seq (.branch k Q)).seq (.erase k),b.plus e,fun x => ?_⟩
  obtain ⟨h₀,hbranch⟩ := hq (f x).head? ⟨x,rfl⟩
  refine ⟨(h₀.trans (hqle _ _)).trans (b.le_left _ _),?_⟩
  intro A hA s hs hfr
  have q₁ := (hp x).2 A hA s hs hfr.succ
  rw [hfr.get,List.append_nil] at q₁
  have hsi : s.put k (f x) i = enc x := by rw [Store.away (Nat.ne_of_lt hi),hs]
  have q₂ := Program.exec_branch k Q (by simp) (hbranch A hA _ hsi (hfr.reserve _))
  have r := (q₁.seq q₂).seq (Program.erase_run k _).exec
  rw [Store.away (Nat.ne_of_gt hj),Store.here,Store.commute (Nat.ne_of_lt hj),
      Store.put_put,hfr.restore,Store.away (Nat.ne_of_lt hj)] at r
  refine r.mono (le_trans ?_ (b.le_plus e _))
  have he : 3 * p.eval (enc x).length + 2 ≤ e.eval (enc x).length := by
    simpa only [Bound.eval_times,Bound.eval_const] using
      (Bound.le_plus ((Bound.const 3).times p) (.const 2) (enc x).length)
  have hl := (hp x).1
  have hq₀ := hqle (f x).head? (enc x).length
  dsimp
  omega

end Builds

end Holant.Oracle

