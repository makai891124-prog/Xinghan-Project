import FifteenPathPair
import FifteenEchoChain

/-!
交错的两条链。路径条件只剩一个不等式。十段时全局可问的十四问足够，在分组内即使不限距离也需要十五问。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

/-- Physical segments 1 and 3 lie on the same strip, as do 2 and 4. -/
def zig (n : Nat) : Blocks n := fun i => i.val%2

theorem lengths (n) : size (zig n)=duo ((n+1)/2) (n/2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    funext i
    match n with
    | 0 => simp [size,duo]
    | 1 =>
      rw [size]
      change (0 + if (0:Nat)=i then 1 else 0)=_
      by_cases x : i=0
      · subst i;rfl
      simp [duo,x,Ne.symm x]
    | m+2 =>
      have k : tail (tail (zig (m+2)))=zig m := by
        funext p
        simp [tail,zig]
        omega
      rw [size,size,k,ih m (by omega)]
      change (duo ((m+1)/2) (m/2) i + (if 1=i then 1 else 0) +
        (if 0=i then 1 else 0))=_
      by_cases x : i=0
      · subst i;simp [duo];omega
      by_cases y : i=1
      · subst i;simp [duo]
      simp [duo,x,y,Ne.symm x,Ne.symm y]

theorem alternating (o : Order (zig n)) {d} (h : 0<d) :
    Walk o (n+(d+1)) (fun _ => 0) ↔ n/2+d+1≤2^d := by
  have a : size (zig n) 1=n/2 := by rw [lengths];rfl
  have b : size (zig n) 0=(n+1)/2 := by rw [lengths];rfl
  have y (i : Nat) (v : i≠0) (w : i≠1) : size (zig n) i=0 := by
    simp [lengths,duo,v,w]
  rw [two_paths o (i:=0) (j:=1) (by decide) (by omega) (by omega) y h,a]

theorem ten :
    ¬Survey (zig 10) 14 (fun _ => 0) ∧
    Walk (standard (zig 10)) 15 (fun _ => 0) ∧
    possible 10 14 := by
  have e := alternating (standard (zig 10)) (d:=3) (by decide)
  have p := alternating (standard (zig 10)) (d:=4) (by decide)
  refine ⟨?_,p.mpr (by decide),?_⟩
  · intro v
    exact (by decide : ¬10/2+3+1≤2^3)
      (e.mp (execute _ (allocate (d:=4) v)))
  exact (sharp 10 4).mpr (by decide)

end Xinghan.Marked.Contact.Span.Echo.Local
