import FifteenWideFrame

/-!
相关式里同含 x 的各行中，留下一行作参照。其余行改成与参照行的差。
-/
namespace Xinghan.Marked.Wide

open Q Pivot

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}
variable {a b h : List (List S)}

def Lit (d : S → Nat) (a : List (List S)) := ∀ l ∈ a, ∀ i ∈ l, 0 < d i

theorem eliminate (f : x ∉ s) (n : s.Nodup) (z : d x = 0)
    (o : Lit d (l::a)) (u : used s (l::a)) (v : used (x::s) h)
    (c : Clean (l::a)) (w : Clean h)
    (e : degreeZero (x::s) (joined x l a :: (x::l) :: surround x a h) d) :
    doubled (x::s) (joined x l a :: (x::l) :: surround x a h) d =
    doubled s (mix l a ++ shed x h) d := by
  induction a generalizing h with
  | nil => exact wide_square f n w v z (o _ List.mem_cons_self) (here_used u) e
  | cons r a ih =>
    have ul := here_used u
    have ur := here_used (rest_used u)
    have ua := rest_used (rest_used u)
    have cl := c _ List.mem_cons_self
    have cr := rest_clean c _ List.mem_cons_self
    have ca := rest_clean (rest_clean c)
    have m : doubled (x::s) (joined x l a :: (x::l) :: (x::r) :: surround x a h) d =
        doubled (x::s) (joined x l a :: (x::l) :: surround x a ((x::r)::h)) d :=
      row_perm _ _ ((List.perm_cons_append_cons (x::r)
        (List.Perm.refl ((a.map fun i => x::i)++h))).cons _ |>.cons _)
    have k := ih (h := (x::r)::h) (by
      intro q k
      rcases List.mem_cons.mp k with rfl|m
      · exact o _ List.mem_cons_self
      exact o _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) (row_used u) (front_used (lift_used x ur) v)
      (clean_cons cl ca) (clean_cons (lift_clean f ur cr) w)
      (by simp [degreeZero,surround] at e ⊢; omega)
    have j := wide_square f n (l := r) (ls := (x::l)::surround x a h)
      (clean_cons (lift_clean f ul cl) (ring_clean f ua ca w))
      (front_used (lift_used x ul) (ring_used ua v)) z (o r (by simp)) ur
      (by simpa [degreeZero,surround] using e)
    rw [show shed x ((x::l)::surround x a h) = l::(a++shed x h) by
      rw [← shed_ring x a h]; simp [shed]] at j
    have y := mix_rows (d := d) n a (front_used ul (use_parts ua (shed_used w v)))
      (o _ List.mem_cons_self) (by simp [degreeZero,surround,shed,timesUsed,z] at e ⊢; omega)
    change doubled _ (joined x l (r::a) :: (x::l) :: (x::r) :: surround x a h) _ =
      doubled s (cancelSeeds (l++r) :: (mix l a ++ shed x h)) d
    rw [joined_next,row_sum,row_perm _ _ ((List.Perm.swap _ _ _).cons (x::r)),j,y,m,k,
        first_cancel,row_sum]
    rw [show shed x ((x::r)::h) = r::shed x h by simp [shed]]
    exact congrArg (fun b => _ + b)
      (row_perm s d (List.perm_cons_append_cons r
        (List.Perm.refl (mix l a ++ shed x h))).symm)

end Xinghan.Marked.Wide
