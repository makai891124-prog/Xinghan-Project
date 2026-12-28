import FifteenFrameFloor

/-!
前面三个问题确定方向，随后每位只问一题。预排时两道全局问题与每个位置的三问共同决定方向和词。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Compass
open Q Edge
variable {n : Nat}

theorem follow {p : State n → Prop}
    (h : ∀ x y, p x → p y → code3 x.1=code3 y.1) : Learn read p n := by
  by_cases d : ∃ z, p z
  · obtain ⟨z,hz⟩ := d
    let qs := (List.finRange n).map (fun i => column n (anchor z.1) i false)
    have l : qs.length=n := by simp [qs]
    refine (congrArg (Learn (@read n) p) l).mp (checklist read qs p ?_)
    rintro ⟨f,w⟩ ⟨g,v⟩ a b eq
    have i : f=z.1 := separate f z.1 (h (f,w) z a hz)
    have j : g=z.1 := separate g z.1 (h (g,v) z b hz)
    subst f g
    have k : w=v := by
      funext u
      rw [←lookup z.1 w u,←lookup z.1 v u]
      exact eq _ (List.mem_map.mpr ⟨u,List.mem_finRange _,rfl⟩)
    rw [k]
  exact .done (fun x _ u _ => (d ⟨x,u⟩).elim)

theorem adaptive : strategy n (n+3) := by
  unfold strategy
  apply Learn.branch (fixed n 0 1)
  intro a
  apply Learn.branch (fixed n 0 28)
  intro b
  apply Learn.branch (fixed n 2 19)
  intro c
  apply follow
  rintro x y ⟨⟨⟨_,xa⟩,xb⟩,xc⟩ ⟨⟨⟨_,ya⟩,yb⟩,yc⟩
  exact Prod.ext (xa.trans ya.symm)
    (Prod.ext (xb.trans yb.symm) (xc.trans yc.symm))

def roots (n : Nat) := [fixed n 13 26,fixed n 15 34]
def triple (i : Fin n) :=
  [column n 18 i false,column n 19 i true,column n 1 i true]

def clean (n : Nat) := roots n ++ (List.finRange n).flatMap triple

def print5 (f : Face) (b : Bool) :=
  (grid f 13 26,grid f 15 34,signs f 18 b,signs f 19 (!b),signs f 1 (!b))

set_option maxHeartbeats 800000 in
theorem distinguish (f g : Face) (x y : Bool) (e : print5 f x=print5 g y) : f=g ∧ x=y := by
  revert e f g x y
  decide

theorem dist_zero (x y : State n) (s) :
    dist x y s=0 ↔ ∀ q ∈ s, read x q=read y q := by
  induction s with
  | nil => simp [dist]
  | cons q s ih => simp [dist,cost_zero,ih]

theorem many_length (l : Fin n → List (Query n)) (sz)
    (h : ∀ i, (l i).length=sz) (r : List (Fin n)) :
    (r.flatMap l).length=r.length*sz := by
  induction r with
  | nil => simp
  | cons i r ih =>
    simp [ih,h,Nat.succ_mul,Nat.add_comm]

theorem clean_len (n : Nat) : (clean n).length=3*n+2 := by
  have h := many_length (@triple n) 3 (fun _ => rfl) (List.finRange n)
  rw [clean,List.length_append,h,List.length_finRange]
  have z : (roots n).length=2 := rfl
  omega

theorem perfect (g : 0<n) : Safe 1 (clean n) := by
  rintro ⟨f,x⟩ ⟨k,y⟩ d
  apply Nat.le_of_not_gt
  intro m
  have a := (dist_zero (f,x) (k,y) (clean n)).mp (by omega)
  have both (i : Fin n) : f=k ∧ x i=y i := by
    apply distinguish
    have u : grid f 13 26=grid k 13 26 := a (fixed n 13 26) (by simp [clean,roots])
    have v : grid f 15 34=grid k 15 34 := a (fixed n 15 34) (by simp [clean,roots])
    have r (q : Query n) (h : q ∈ triple i) := a q
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,h⟩))
    have p := r _ (List.mem_cons_self ..)
    have t := r _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have w := r _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [entry,Bool.xor_false,Bool.xor_true] at p t w
    exact Prod.ext u (Prod.ext v (Prod.ext p (Prod.ext t w)))
  exact d (Prod.ext (both ⟨0,g⟩).1 (funext fun i => (both i).2))

end Xinghan.Marked.Contact.Span.Echo.Compass
