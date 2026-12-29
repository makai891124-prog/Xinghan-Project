import FifteenListenSame

/-!
从任意五位三进制数反求五条边的点数。这里逐项解三个线性关系，无需试过所有点表。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}
variable {x y : State}

def five (u v w y t : P) : Nat → P
  | 3 => u
  | 4 => v
  | 5 => w
  | 7 => y
  | 8 => t
  | _ => .z

theorem write (u v w y t : P) :
    save (five u v w y t) = ⟨(u+w)+(v+(y+t)),(u+ -w)+ -y,
      -(u+ -w)+ -y,(u+ -w)+ -v,((u+ -w)+ -y)+t⟩ := by
  simp only [five,save,inner,charge,key,base,red,jade,blue,weight,paint3,ztimes,
    timesz,timesa,timesb,mul1,← exp_add,unpack,pz,zp,
    show -P.a=P.b from rfl,show -P.b=P.a from rfl,show -P.z=P.z from rfl,
    show P.b+P.a=P.z from rfl,invp,nn,assocp]
  rw [← assocp v,addp v w,assocp w,addp (-v) (-w)]

def compose (s d v y t : P) := five (-(s+d)) v (d+ -s) y t

theorem assembly (s d v y t : P) :
    save (compose s d v y t) = ⟨s+(v+(y+t)),d+ -y,-d+ -y,d+ -v,(d+ -y)+t⟩ := by
  have a : -(s+d)+(d+ -s)=s := by cases s <;> cases d <;> rfl
  have b : -(s+d)+ -(d+ -s)=d := by cases s <;> cases d <;> rfl
  rw [compose,write,a,b]

def fill (x : State) : Nat → P :=
  let d := x.first+ -x.core
  let y := x.core+x.first
  let v := d+ -x.second
  let t := x.third+ -x.core
  compose (x.total+ -(v+(y+t))) d v y t

theorem saved (x : State) : save (fill x) = x := by
  rcases x with ⟨r,i,j,k,l⟩
  have a : (j+ -i)+ -(i+j)=i := by cases j <;> cases i <;> rfl
  have b : -(j+ -i)+ -(i+j)=j := by cases j <;> cases i <;> rfl
  have f (u v : P) : u+ -(u+ -v)=v := by cases u <;> cases v <;> rfl
  simp only [fill,assembly,assocp r,np,zp,a,b,f]
  rw [← assocp,addp i l,assocp,pn,zp]

end Xinghan.Marked.Listen
