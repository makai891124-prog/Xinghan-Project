import FifteenFloorLimit

/-!
两组问题共用一棵有限提问树。从已问不超过两道第 1 组题和三道第 2 组单点题开始，若将这段花费与未来开销合计，十六点不够。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}
variable {U V A : List Probe} {r : P} {k : Bool → Physical}

theorem finish (a : exact g s) (h : PaidOnly g)
    (i : Holds (shard .a U) g) (j : Holds (remain l) g)
    (t : U.length≤2) (r : l.length≤3)
    (w : 2*U.length+l.length+worst fee s≤16) : False := by
  induction s generalizing g U l with
  | stop =>
    have d := one_needed (use_sub i a) t
    simp [worst] at d
  | fork p k ih =>
    by_cases full : l.length=3
    · exact last_three a h i j t full w
    have room : l.length≤2 := by omega
    have b := under h (shape p) false
    have y := less a false
    cases f : (shape p).total with
    | z =>
      exact ih false y b (elsewhere i (layer _ _) (by rw [f];decide))
        (elsewhere j (only_b _) (by rw [f];decide)) t r (by rw [worst] at w; omega)
    | a =>
      have jj := elsewhere j (only_b _) (a:=shape p) (by rw [f];decide)
      have := one_cost f
      rw [worst] at w
      have un : (p::U).length≤2 := by
        have q := last_two (use_sub jj y) room
        rw [List.length_cons]; omega
      exact ih false y b (add_left f i) jj un r (by rw [List.length_cons];omega)
    | b =>
      rcases two_cost f with small|big
      · obtain ⟨e,u⟩ := Faces.one small
        have jj := follow j (shape p) false
        rw [← add_single u] at jj
        rw [worst] at w
        exact ih false y b (elsewhere i (layer _ _) (by rw [f];decide)) jj t
          (by rw [List.length_cons];omega) (by rw [List.length_cons];omega)
      exact too_fast a i j t f big w

def without (g : Event) : Event := fun x => g x && decide (x.total≠.z)

theorem minus (i : Holds b g) (u : PaidOnly b) : Holds b (without g) := by
  intro x t
  simp [without,i x t,u x t]

theorem forget_zero (a : exact g s)
    (i : Holds (shard .a U) g) (j : Holds (remain l) g)
    (t : U.length≤2) (r : l.length≤3)
    (w : 2*U.length+l.length+worst fee s≤16) : False := by
  have h : PaidOnly (without g) :=
    fun _ f => of_decide_eq_true (Bool.and_eq_true_iff.mp f).2
  have k : Holds (without g) g := fun _ f => (Bool.and_eq_true_iff.mp f).1
  exact finish (use_sub k a) h
    (minus i (any_group (layer _ _) (by decide)))
    (minus j (any_group (only_b _) (by decide))) t r w

end Xinghan.Marked.Listen.Hear.Floor
