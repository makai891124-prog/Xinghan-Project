import FifteenFloorReal

/-!
把投入预算前要说清的事写进类型。先定义只添一点、确实见亮、还原全部单点回答、已知输入在第 2 组时的真实费用。
-/
namespace Xinghan.Marked.Listen.Hear.Task

open Q DASFoundations Tree Faces

variable {x y : State} {s : Physical} {d b : Table} {p : Probe} {n m : Nat}

def Each (a : Probe → Prop) : Physical → Prop
  | stop => True
  | fork p k => a p ∧ ∀ v, Each a (k v)

def Single (s : Physical) := Each (fun p => fee p=1) s
def Second (d : Table) := (save d).total=P.b
def Scores (s : Physical) (n m : Nat) := ∀ d,Second d →
    (execute d s).length≤n ∧ Fee.outlay s d≤m

def Relays (s : Physical) := ∀ d b,Second d → Second b →
    execute d s=execute b s → Faces.Same (save d) (save b)

theorem length_bill (h : Single s) (d : Table) :
    Fee.outlay s d=(execute d s).length := by
  induction s with
  | stop => rfl
  | fork p k ih =>
    have t : fee p=1 ∧ ∀ z,Single (k z) := h
    rw [Fee.outlay,t.1,ih _ (t.2 _),execute,logBits,List.length_cons,Nat.add_comm]

theorem track_one (h : Single s) : singleOnly s := by
  induction s with
  | stop => simp [singleOnly,track]
  | fork p k ih =>
    have t : fee p=1 ∧ ∀ z,Single (k z) := h
    intro q m
    rw [track] at m
    rcases List.mem_cons.mp m with rfl|u
    · exact t.1
    exact ih false (t.2 false) q u

theorem same_log {f : Probe → Prop} (h : Each f s)
    (u : ∀ p,f p → high (askAt d p)=high (askAt b p)) :
    execute d s=execute b s := by
  induction s with
  | stop => simp only [execute,logBits]
  | fork p k ih =>
    have k1 := ih (high (askAt b p)) (h.2 _)
    simp only [execute,logBits,u p h.1] at k1 ⊢
    exact congrArg (List.cons _) k1

def fixed : List Probe → Physical
  | [] => stop
  | p::l => fork p (fun _ => fixed l)

theorem fixed_steps (l : List Probe) (d : Table) :
    execute d (fixed l)=l.map (fun p => high (askAt d p)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [fixed,execute,logBits,List.map_cons,← ih];rfl

theorem fixed_one (l : List Probe) (h : ∀ p∈l,fee p=1) : Single (fixed l) := by
  induction l with
  | nil => exact True.intro
  | cons p l ih =>
    exact ⟨h p List.mem_cons_self,fun _ => ih fun q t => h q (List.mem_cons_of_mem _ t)⟩

def fivePlan := fixed (Faces.along basis)

theorem points : Single fivePlan := by
  apply fixed_one
  intro p t
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp t
  exact (face_question _).1

theorem uses (i : 5≤n) (j : 5≤m) : Scores fivePlan n m := by
  intro d _
  rw [length_bill points,fivePlan,fixed_steps,List.length_map]
  exact ⟨i,j⟩

theorem lit : Wins fivePlan := by
  intro d u
  obtain ⟨p,a,h⟩ := (Faces.hits basis).mpr Faces.spanning d u
  rw [fivePlan,fixed_steps]
  exact List.mem_map.mpr ⟨p,a,h⟩

end Xinghan.Marked.Listen.Hear.Task
