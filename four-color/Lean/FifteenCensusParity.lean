import FifteenCensusEight

/-!
把全体面表按人数奇偶逐面异或，得到共同的六面表。任意一轮第一步的计数奇偶由同一份总人数奇偶和五个边位共同决定。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {X Y : Crowd} {p q : Nat → Bool}

def seen (v : Face) (i : Nat) := faceAt i v
def groupSign (X : Crowd) (v : Face) := bit (tally X (seen v) 31)
def always (_ : Nat) := true

theorem all_dark (X : Crowd) : tally X always 31=left X [] := rfl

theorem step_parity (X : Crowd) (e : Border) (n : Nat) :
    (tally X (dark [e]) n+tally X (seen e.left) n+tally X (seen e.right) n)%2=
      tally X always n%2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,tally,tally]
    have g : dark [e] n= !(seen e.left n ^^ seen e.right n) := by
      simp [dark,Border.read,seen]
    rw [g,show always n=true by rfl]
    cases seen e.left n <;> cases seen e.right n <;> simp only [Bool.xor_false,Bool.xor_true,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem along_edge (X : Crowd) (e : Border) :
    (left X [e]+(e.read (groupSign X)).toNat)%2=left X []%2 := by
  have t := step_parity X e 31
  rw [all_dark] at t
  have mix (x y : Nat) : (bit x ^^ bit y).toNat=(x+y)%2 := by
    have a := Faces.expand x
    have b := Faces.expand y
    revert a b
    cases bit x <;> cases bit y <;> simp <;> omega
  rw [Border.read,groupSign,groupSign,mix,left]
  omega

theorem edge_eq (u : left X []%2=left Y []%2) (e : Border) :
    left X [e]%2=left Y [e]%2 ↔ e.read (groupSign X)=e.read (groupSign Y) := by
  have f := along_edge X e
  have g := along_edge Y e
  have h := (e.read (groupSign X)).toNat_lt
  have k := (e.read (groupSign Y)).toNat_lt
  constructor
  · intro p
    have z : (e.read (groupSign X)).toNat=(e.read (groupSign Y)).toNat := by omega
    revert z
    cases e.read (groupSign X) <;> cases e.read (groupSign Y) <;> decide
  intro a
  rw [a] at f
  omega

def baseRows : List (List Border) := []::basis.map (fun e => [e])

theorem five_bits (u : same 2 baseRows X Y) (l : List Border) :
    left X (l.take 1)%2=left Y (l.take 1)%2 := by
  have t := u [] List.mem_cons_self
  cases l with
  | nil => exact t
  | cons e l =>
    have a : ∀ v∈basis,v.read (groupSign X)=v.read (groupSign Y) := by
      intro v y
      apply (edge_eq t v).mp
      exact u [v] (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,y,rfl⟩))
    obtain ⟨z,h⟩ := Faces.difference spanning a
    apply (edge_eq t e).mpr
    rw [Border.read,Border.read,h,h]
    cases groupSign X e.left <;> cases groupSign X e.right <;> cases z <;> rfl

end Xinghan.Marked.Listen.Hear.Census
