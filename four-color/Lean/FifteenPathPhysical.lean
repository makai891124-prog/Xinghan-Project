import FifteenPathOnly

/-!
按原物理段号的奇偶建立两条线。每一个上界问题用指定的真实标号边实现。常数读数可以用第 4 号边，也可由控制器自行提供。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

open Compass Edge

def index (j k : Nat) := if k=0 then 0 else 2*(k-1)+j+1

theorem located {j k} (p : 0<k) (h : k≤size (zig n) j) :
    ∃ a : Fin n, index j k=a.val+1 ∧ zig n a=j := by
  rw [lengths] at h
  by_cases u : j=0
  · subst j;simp [duo] at h
    exact ⟨⟨2*(k-1),by omega⟩,by simp [index,Nat.ne_of_gt p],by simp [zig]⟩
  by_cases v : j=1
  · subst j;simp [duo] at h
    exact ⟨⟨2*(k-1)+1,by omega⟩,by simp [index,Nat.ne_of_gt p],by simp [zig]⟩
  simp [duo,u,v] at h
  omega

def bench (n) : Row (zig n) where
  pos := index
  ref := fun _ => rfl
  real := fun _ _ p h => located p h
  cover := by
    intro p
    refine ⟨p.val/2+1,by omega,?_,?_⟩
    · rw [lengths]
      simp only [duo,zig]
      by_cases z : p.val%2=0
      · simp [z];omega
      simp [show p.val%2=1 by omega];omega
    simp [index,zig]
    omega
  todo := (rows (zig n)).todo
  count := (rows (zig n)).count
  elements := (rows (zig n)).elements

/-- A manual proof using face boundaries supplies these conditions.
    No assumption about a word or a coloring occurs. -/
structure Menu (R : Query n → Prop) : Prop where
  rule : ∀ q, R q → within q
  one : ∀ i, R (letter i)
  two : ∀ i j, i.val+2=j.val → R (across i j)
  ref : R (Compass.fixed n 4 4)

def realizes (f : Face) (R : Query n → Prop) (l : Link) :=
  ∃ (q : Query n) (x : Bool), R q ∧ ∀ w, Compass.read (f,w) q=(ask w l ^^ x)

variable {R : Query n → Prop} {f : Face}

theorem simple (g : Menu R) (p : Compass.parity f=true) (j k : Nat)
    (h : k≤size (zig n) j) : realizes f R (0,index j k) := by
  by_cases u : k=0
  · subst k
    exact ⟨Compass.fixed n 4 4,true,g.ref,fun w => by
      simp [ask,index,wire_zero,Compass.read,Compass.fixed,old,(one_look f).1,p]⟩
  obtain ⟨a,y,_⟩ := located (by omega) h
  rw [y]
  exact ⟨letter a,false,g.one _,fun w => by rw [letter_read p,local_read,Bool.xor_false]⟩

theorem couple (g : Menu R) (p : Compass.parity f=true) (j k : Nat)
    (h : k<size (zig n) j) : realizes f R (index j k,index j (k+1)) := by
  by_cases u : k=0
  · subst k;exact simple g p j 1 h
  obtain ⟨a,y,_⟩ := located (k:=k) (by omega) (Nat.le_of_lt h)
  obtain ⟨b,v,_⟩ := located (k:=k+1) (by omega) h
  have r : a.val+2=b.val := by
    simp [index,u] at v y;omega
  rw [y,v]
  refine ⟨across a b,true,g.two _ _ r,fun w => ?_⟩
  simp [across_read p,ask,wire_letter]

theorem place (g : Menu R) (p : Compass.parity f=true) {q}
    (a : available (bench n).order q) : realizes f R q := by
  rcases a with ⟨x,h,rfl⟩|⟨j,k,h,rfl⟩
  · exact couple g p x.1 x.2 h
  exact simple g p j k h

end Xinghan.Marked.Contact.Span.Echo.Local
