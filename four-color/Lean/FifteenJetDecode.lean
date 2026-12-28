import FifteenJetSpectra

/-!
四点和五点的预排提问直接用同一份闭合和同一份带标记答案。五点同时给出左端信息和一位中段选择。
-/
namespace Xinghan.Marked.Contact.Span.Reach.Tangent
open Q
variable {n : Nat}

open EndFilm

def leftProbe (n : Nat) : Marks n := [.a 18,.b 22,.a 4,.a 4]
def bitProbe (i : Fin n) : Marks n := [.a 19,.b 22,.h i 4,.h i 4]
def fused (i : Fin n) : Marks n := [.a 18,.b 22,.h i 4,.a 0,.a 0]

def firstCode : EndFilm → Reply
  | D => (false,false,false)
  | C => (true,false,false)
  | S => (true,true,false)

def combined : EndFilm → Bool → Reply
  | D,t => (false,false,t)
  | C,t => (true,true,!t)
  | S,t => (true,false,!t)

theorem read_left (k) (w : Word n) : answer k w (leftProbe n)=firstCode k := by
  cases k <;> rfl

set_option maxHeartbeats 1000000 in
theorem read_bit (x : State n) (i : Fin n) : bright x (bitProbe i)=(true,!(x.2 i),false) := by
  obtain ⟨v,w⟩ := x
  simp only [bright,bitProbe,answer,layer,takeSum,center,toL,toR,toH,absentL,absentR]
  cases h : w i <;> simp only [value,hpart,List.map,h] <;> cases v <;> rfl

set_option maxHeartbeats 2500000 in
theorem read_fused (k) (w : Word n) (i : Fin n) :
    answer k w (fused i)=combined k (w i) := by
  simp only [fused,answer,layer,takeSum,center,toL,toR,toH,absentL,absentR]
  cases h : w i <;> simp only [value,hpart,List.map,h] <;> cases k <;> rfl


def decode4 (r : Marks n → Reply) : State n :=
  ((r (leftProbe n)).2.1,fun i => !(r (bitProbe i)).2.1)

def fromTag (r : Reply) := if r.1 then if r.2.1 then C else S else D

def fromBit (r : Reply) := if r.1 then !r.2.2 else r.2.2

def decode5 (i : Fin n) (r : Marks n → Reply) : EndFilm × Word n :=
  (fromTag (r (fused i)),fun j => fromBit (r (fused j)))

theorem combined_decodes (k t) :
    fromTag (combined k t)=k ∧ fromBit (combined k t)=t := by
  cases k <;> cases t <;> exact ⟨rfl,rfl⟩

theorem four_reads (x : State n) : decode4 (bright x)=x := by
  apply Prod.ext
  · change (answer (typeOf x.1) x.2 (leftProbe n)).2.1=_
    rw [read_left]
    cases x.1 <;> rfl
  funext i
  simp only [decode4,read_bit,Bool.not_not]

theorem five_reads (k) (w : Word n) (i : Fin n) : decode5 i (answer k w)=(k,w) := by
  apply Prod.ext
  · simp only [decode5,read_fused]
    exact (combined_decodes _ _).1
  funext j
  simp only [decode5,read_fused]
  exact (combined_decodes _ _).2

theorem no_middle (k) (w : Word 0) :
    let r := answer k w (leftProbe 0)
    (if r.1 then if r.2.1 then S else C else D)=k := by cases k <;> rfl

end Xinghan.Marked.Contact.Span.Reach.Tangent
