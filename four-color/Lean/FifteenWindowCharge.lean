import FifteenWindowWidth

/-!
奇偶任务的每个完整窗口都要付至少六问额外费用。相邻窗口可共用一轮，隔一个的窗口互不重叠。分别估计整表与删去首轮后的费用，防止重复计费。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Window

open Faces
variable {a b c e : Route} {L M N R P S T U : Schedule} {X Y Z : Crowd}
variable {n m k i j d r : Nat}

def toll (n : Nat) : Int := 6*((n:Int)/2+1)

theorem charged (u : 0<d) (v : d%2=0) (a : Safe d X (n+1) L) (h : proper L) :
    toll n≤excess L ∧ toll (n+1)-6≤excess L.tail := by
  induction n generalizing L with
  | zero =>
    have k := odd_count u v (tight (last a)).2 h
    have p : proper L.tail := fun _ t => h _ (List.mem_of_mem_tail t)
    exact ⟨k,nonnegative p⟩
  | succ n ih =>
    obtain ⟨P,e,S,rfl,b,c⟩ := must_cut a
    have dp : P≠[] := by
      have k := mod_two u v X _ b
      intro t
      simp [t] at k
    have r := proper_both.mp h
    obtain ⟨f,g⟩ := ih c r.2
    have hp := proper_both.mpr (show proper P ∧ proper [e] from
      ⟨r.1,fun i m => r.2 _ (by simp at m;rw [m];simp)⟩)
    have p := odd_count u v b hp
    have j : excess (P++e::S)=excess (P++[e])+excess S := by
      rw [← apart,List.append_assoc];rfl
    have q : excess (P++e::S).tail=excess P.tail+excess (e::S) := by
      cases P with
      | nil => contradiction
      | cons t P => exact apart _ _
    have t : proper P.tail := fun _ z => r.1 _ (List.mem_of_mem_tail z)
    have w := nonnegative t
    rw [List.tail_cons] at g
    rw [j,q]
    unfold toll at *
    omega

def budget (r n : Nat) (x : Int) := 143*(span r n:Int)+x

theorem cost_even (u : 0<d) (v : d%2=0) (a : Safe d X (n+1) L) (h : proper L) :
    span 8 n≤L.length ∧ budget 8 n (toll n)≤bill L := by
  have k := lower (mod_two u v X) a
  have p := (charged u v a h).1
  unfold excess at p
  unfold budget
  exact ⟨k,by omega⟩

theorem cost_base (u : Width d X 7) (a : Safe d X (n+1) L) (h : proper L) :
    span 7 n≤L.length ∧ budget 7 n 0≤bill L := by
  have k := lower u a
  have := base_cost h
  unfold budget
  exact ⟨k,by omega⟩

end Xinghan.Marked.Listen.Hear.Census.Window
