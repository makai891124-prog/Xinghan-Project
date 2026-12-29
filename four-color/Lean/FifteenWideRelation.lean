import FifteenWideEliminate

/-!
相关式中不含空盘的行可移出相关式，仍然作为原乘积因子保留。
-/
namespace Xinghan.Marked.Wide

open Q Pivot

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}
variable {a b h : List (List S)}

theorem detach (f : x ∉ s) (n : s.Nodup)
    (o : Lit d b) (u : used s b) (v : used (x::s) h)
    (e : degreeZero (x::s) ((b.flatten++l)::(b++h)) d) :
    doubled (x::s) ((b.flatten++l)::(b++h)) d =
    doubled (x::s) (l::(b++h)) d := by
  induction b generalizing h with
  | nil => rfl
  | cons k b ih =>
    have w := here_used u
    have j := rest_used u
    let p := List.perm_cons_append_cons k (List.Perm.refl (b++h))
    have y : used (x::s) (k::(b++h)) :=
      front_used (fun _ i => List.mem_cons_of_mem _ (w _ i)) (use_parts (widen x j) v)
    have dark := square_dark (l := k) (List.nodup_cons.mpr ⟨f,n⟩) y (d := d)
      (o _ List.mem_cons_self) (by simpa [degreeZero] using e)
    have z := ih (fun _ m => o _ (List.mem_cons_of_mem _ m)) j (front_used (fun _ i => List.mem_cons_of_mem _ (w _ i)) v)
      (by simp [degreeZero] at e ⊢; omega)
    rw [List.flatten_cons,List.append_assoc,List.cons_append,row_sum,dark,zero_add,
        row_perm _ _ (p.cons _),z,← row_perm _ _ (p.cons l)]

theorem away (f : x ∉ s) (n : s.Nodup)
    (o : ∀ i ∈ s, 0 < d i) (u : used s b) (v : used (x::s) h)
    (e : degreeZero (x::s) (b.flatten::(b++h)) d) :
    doubled (x::s) (b.flatten::(b++h)) d = 0 := by
  have k := detach (l := []) f n (fun _ j _ m => o _ (u _ j _ m)) u v (by simpa using e)
  rw [List.append_nil] at k
  rw [k,doubled,show gates ([]::(b++h)) = (fun _ => 0) by
    funext c; simp [gates,wire,zero_mul],read_zero]

def packet (x : S) (l : List S) (a b h : List (List S)) : List (List S) :=
  (b.flatten ++ joined x l a) :: (b ++ (x::l)::surround x a h)

def shorter (x : S) (l : List S) (a b h : List (List S)) := mix l a ++ (b ++ shed x h)

omit [DecidableEq S] in
theorem slide (x : S) (l : List S) (a b h : List (List S)) :
    (b ++ (x::l)::surround x a h).Perm ((x::l)::surround x a (b++h)) := by
  refine (List.perm_cons_append_cons _ (List.Perm.refl _)).symm.trans (List.Perm.cons _ ?_)
  rw [surround,surround,← List.append_assoc,← List.append_assoc]
  exact List.perm_append_comm.append_right h


theorem shorten_local (f : x ∉ s) (n : s.Nodup) (z : d x = 0)
    (o : Lit d (l::a)) (p : Lit d b) (u : used s (l::a)) (v : used s b) (w : used (x::s) h)
    (c : Clean (l::a)) (r : Clean b) (g : Clean h)
    (e : degreeZero (x::s) (packet x l a b h) d) :
    doubled (x::s) (packet x l a b h) d = doubled s (shorter x l a b h) d := by
  have j := front_used (lift_used x (here_used u)) (ring_used (rest_used u) w)
  rw [packet,detach f n p v j e,row_perm _ _ ((slide x l a b h).cons _)]
  rw [eliminate f n z o u (use_parts (widen x v) w) c (clean_parts r g)
    (by simp [degreeZero,packet,surround] at e ⊢; omega),shed_fresh f v]
  rfl

theorem shorten (f : x ∉ s) (n : s.Nodup) (z : d x = 0)
    (o : ∀ i ∈ s, 0 < d i) (u : used s (l::a)) (v : used s b) (w : used (x::s) h)
    (c : Clean (l::a)) (r : Clean b) (g : Clean h)
    (e : degreeZero (x::s) (packet x l a b h) d) :
    doubled (x::s) (packet x l a b h) d = doubled s (shorter x l a b h) d :=
  shorten_local f n z (fun _ i _ m => o _ (u _ i _ m))
    (fun _ i _ m => o _ (v _ i _ m)) u v w c r g e

theorem shorter_length (x : S) (l : List S) (a b h : List (List S)) :
    (packet x l a b h).length = (shorter x l a b h).length + 2 := by
  simp [packet,shorter,surround,shed,mix]
  omega

theorem shorter_degree (z : d x = 0) :
    degreeZero (x::s) (packet x l a b h) d ↔ degreeZero s (shorter x l a b h) d := by
  rw [degreeZero,degreeZero,timesUsed,z,List.length_cons,shorter_length]
  omega

theorem shorter_used (u : used s (l::a)) (v : used s b) (w : used (x::s) h)
    (g : Clean h) :
    used s (shorter x l a b h) := use_parts (mix_used u) (use_parts v (shed_used g w))

theorem shorter_clean (x : S) (l : List S) (a : List (List S)) (r : Clean b) (g : Clean h) :
    Clean (shorter x l a b h) := clean_parts (mix_clean l a) (clean_parts r (shed_clean x g))

end Xinghan.Marked.Wide
