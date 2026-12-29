import FifteenFareAxes

/-!
三个非核心位置的每个排列都有明确的逆。把行和盲点一起重排保持全部读数。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}
variable {m : Nat}
variable {d : Axes}

def frame123 : Axes :=
  ⟨.z,.b,.a,by decide,by decide,by decide,
   (fun x => ⟨x.total,x.core,x.first,x.second,x.third⟩),
   (fun x => ⟨x.total,x.core,x.first,x.second,x.third⟩),
   fun _ => rfl,fun _ => rfl,fun _ q => ⟨q.1,q.2.1,q.2.2⟩,
   by intros; rfl⟩

def frame213 : Axes :=
  ⟨.b,.z,.a,by decide,by decide,by decide,
   (fun x => ⟨x.total,x.core,x.second,x.first,x.third⟩),
   (fun x => ⟨x.total,x.core,x.second,x.first,x.third⟩),
   fun _ => rfl,fun _ => rfl,fun _ q => ⟨q.2.1,q.1,q.2.2⟩,
   by intros; simp only [measure,Bool.xor_left_comm]⟩

def frame132 : Axes :=
  ⟨.z,.a,.b,by decide,by decide,by decide,
   (fun x => ⟨x.total,x.core,x.first,x.third,x.second⟩),
   (fun x => ⟨x.total,x.core,x.first,x.third,x.second⟩),
   fun _ => rfl,fun _ => rfl,fun _ q => ⟨q.1,q.2.2,q.2.1⟩,
   by intros; simp only [measure,Bool.xor_comm]⟩

def frame312 : Axes :=
  ⟨.a,.z,.b,by decide,by decide,by decide,
   (fun x => ⟨x.total,x.core,x.third,x.first,x.second⟩),
   (fun x => ⟨x.total,x.core,x.second,x.third,x.first⟩),
   fun _ => rfl,fun _ => rfl,fun _ q => ⟨q.2.2,q.1,q.2.1⟩,
   by intros; simp only [measure,Bool.xor_comm,Bool.xor_assoc]⟩

def frame231 : Axes :=
  ⟨.b,.a,.z,by decide,by decide,by decide,
   (fun x => ⟨x.total,x.core,x.second,x.third,x.first⟩),
   (fun x => ⟨x.total,x.core,x.third,x.first,x.second⟩),
   fun _ => rfl,fun _ => rfl,fun _ q => ⟨q.2.1,q.2.2,q.1⟩,
   by intros; simp only [measure,Bool.xor_comm,Bool.xor_left_comm]⟩

def frame321 : Axes :=
  ⟨.a,.b,.z,by decide,by decide,by decide,
   (fun x => ⟨x.total,x.core,x.third,x.second,x.first⟩),
   (fun x => ⟨x.total,x.core,x.third,x.second,x.first⟩),
   fun _ => rfl,fun _ => rfl,fun _ q => ⟨q.2.2,q.2.1,q.1⟩,
   by intros; simp only [measure,Bool.xor_comm,Bool.xor_assoc]⟩

end Xinghan.Marked.Listen.Hear.Fee
