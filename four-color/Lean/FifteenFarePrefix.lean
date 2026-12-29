import FifteenHearPrice

/-!
沿着全灭前缀走八步，保留余下的树、真实的加点表和原有的费用上界。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}

def tests (l : List Probe) := l.map shape
def exact (g : Event) (s : Physical) := distinguishes g (translate shape s)
def dark (l : List Probe) := silent (tests l)

theorem room (h : exact g s) (a : depth s ≤ n) : cards g ≤ (2:Int)^n :=
  capacity h (by rwa [same_depth])

theorem less {f : Bool → Physical} (h : exact g (fork p f)) (z : Bool) :
    exact (branch g (shape p) z) (f z) := sub h z

theorem retreat (h : exact g s) (j : Nat) (a : depth s ≤ n+j) :
    ∃ l : List Probe, ∃ u : Physical, l.length≤j ∧ depth u≤n ∧
      paid l + worst fee u ≤ worst fee s ∧ exact (fun x => g x && dark l x) u := by
  induction j generalizing g s with
  | zero =>
    refine ⟨[],s,by simp,by omega,by simp [paid],?_⟩
    simpa [dark,tests,silent] using h
  | succ j ih =>
    cases s with
    | stop =>
      refine ⟨[],stop,by simp,by simp [depth],by simp [paid],?_⟩
      simpa [dark,tests,silent] using h
    | fork p k =>
      rw [depth] at a
      obtain ⟨l,u,b,c,d,h'⟩ := ih (less h false) (by omega)
      refine ⟨p::l,u,by simp; omega,c,?_,?_⟩
      · rw [worst]
        simp [paid] at d ⊢
        omega
      have e : (fun x => g x && dark (p::l) x) =
          (fun x => branch g (shape p) false x && dark l x) := by
        funext x
        simp [dark,tests,silent,branch,Bool.and_assoc]
      rwa [e]

theorem eight (h : Exact s) (a : depth s≤12) :
    ∃ l : List Probe, ∃ u : Physical, l.length≤8 ∧ depth u≤4 ∧
     paid l + worst fee u ≤ worst fee s ∧ exact (dark l) u ∧ cards (dark l)≤16 := by
  have start : exact (fun _ => true) s := fun x y _ _ e => to_ideal h x y e
  obtain ⟨l,u,b,c,d,f⟩ := retreat (n:=4) start 8 a
  simp only [Bool.true_and] at f
  exact ⟨l,u,b,c,d,f,room f c⟩

end Xinghan.Marked.Listen.Hear.Fee
