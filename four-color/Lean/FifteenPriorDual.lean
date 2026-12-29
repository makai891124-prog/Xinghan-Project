import FifteenPriorLedger

/-!
完整性。对任意自然数权重，取各可达集合上的最低剩余费用作下界，所有一步不等式都成立，而且必有一条五问路将初值取等。
-/
namespace Xinghan.Marked.Listen.Hear.Prior

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task Mean

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}
variable {L R T : List Border}
variable {W : Weights}

def Opt (W : Weights) (g : Event) (r : Int) :=
  (∃ l,Clears g l ∧ nextCost W g l=r) ∧
    ∀ l,Clears g l → r≤nextCost W g l

theorem nonnegative (W : Weights) (g : Event) (l : List Border) :
    0≤nextCost W g l := by
  induction l generalizing g with
  | nil => exact Int.le_refl _
  | cons e l ih =>
    rw [nextCost]
    exact Int.add_nonneg (mass_ok ..) (ih _)

theorem smallest (W : Weights) (g : Event) : ∃ r : Int, Board g → Opt W g r := by
  by_cases t : Board g
  · obtain ⟨l,a,u⟩ := attain (nextCost W g) ⟨basis,standard_path g t⟩
      (fun k _ => nonnegative ..)
    exact ⟨_,fun _ => ⟨⟨l,a,rfl⟩,u⟩⟩
  exact ⟨0,fun m => (t m).elim⟩

theorem maximal_bound (W : Weights) :
    ∃ V : Event → Int, Bound W V ∧ ∀ g, Board g → Opt W g (V g) := by
  let V := fun g => Classical.choose (smallest W g)
  have h (g : Event) : Board g → Opt W g (V g) := Classical.choose_spec (smallest W g)
  refine ⟨V,⟨?_,?_⟩,h⟩
  · intro g a v
    exact (h _ a).2 [] (first_zero.mpr v)
  intro g a e
  obtain ⟨l,k,u⟩ := (h _ (onboard a e)).1
  have p := (h g a).2 (e::l) (next_clear.mpr k)
  rwa [nextCost,u] at p

theorem duality (W : Weights) :
    ∃ (V : Event → Int) (l : List Border),
      Bound W V ∧ l.length=5 ∧ Connected l ∧
      V (dimmed [])=pay W (halt l) ∧
      (∀ s,Single s → Wins s → V (dimmed [])≤pay W s) := by
  obtain ⟨V,r,h⟩ := maximal_bound W
  obtain ⟨l,f,k,m,p⟩ := min_route W
  obtain ⟨t,a,u⟩ := (h _ start).1
  refine ⟨V,l,r,f,k,?_,fun _ i j => bound_any r i j⟩
  rw [← measure_cost]
  exact Int.le_antisymm (telescope r start (connects.mpr k))
    (by rw [← u]; exact m t (connects.mp a))

theorem certified {V : Event → Int} (r : Bound W V) (k : Connected l)
    (u : nextCost W (dimmed []) l=V (dimmed [])) :
    Single (halt l) ∧ Wins (halt l) ∧
      ∀ s,Single s → Wins s → pay W (halt l)≤pay W s := by
  rw [measure_cost] at u
  exact ⟨one_per_stop (all_one _),wins_halt k,fun s i j =>
    u.symm ▸ bound_any r i j⟩

end Xinghan.Marked.Listen.Hear.Prior
