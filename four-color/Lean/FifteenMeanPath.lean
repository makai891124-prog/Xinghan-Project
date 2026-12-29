import FifteenMeanFind

/-!
固定这张真表上实际走过的一条路。若只问四次或更少又有一次亮，取沿这条路静默的非恒定面标号，异或到原记录上。所得记录仍非恒定，仍由真表实现。
-/
namespace Xinghan.Marked.Listen.Hear.Mean

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}

def rendered (x : State) (l : List Border) := l.map (fun e => lamp (label e) x)

theorem route (i : Single s) (d : Table) :
    ∃ l, execute d s=rendered (save d) l ∧
      ∀ b : Table, rendered (save d) l=rendered (save b) l → execute d s=execute b s := by
  induction s with
  | stop => exact ⟨[],by simp [execute,logBits,rendered],fun _ _ => by simp [execute,logBits]⟩
  | fork p k ih =>
    obtain ⟨e,f⟩ := Faces.one (p:=p) i.1
    let z := high (askAt d p)
    obtain ⟨l,w,t⟩ := ih z (i.2 z)
    have q (b : Table) : high (askAt b p)=lamp (label e) (save b) := by rw [actual,f]
    refine ⟨e::l,?_,?_⟩
    · change z::execute d (k z)=lamp (label e) (save d)::rendered (save d) l
      rw [w];exact congrArg (fun y => y::rendered (save d) l) (q d)
    intro b h
    have a := List.cons.inj (show lamp (label e) (save d)::rendered (save d) l =
      lamp (label e) (save b)::rendered (save b) l from h)
    have eq : high (askAt b p)=z := (q b).trans (a.1.symm.trans (q d).symm)
    change z::execute d (k z)=high (askAt b p)::execute b (k (high (askAt b p)))
    rw [eq,t _ a.2]

theorem twin (a : x.total=P.b) (k : l.length≤4) (lit : true∈rendered x l) :
    ∃ y,y.total=.b ∧ rendered x l=rendered y l ∧ ¬Faces.Same x y := by
  have j : ¬Connected l := by intro m;have := Faces.five m;omega
  obtain ⟨G,t,u⟩ := Faces.cut j
  have f := displays a
  have b : ¬Constant (Faces.plus (picture x) G) := by
    obtain ⟨e,m,y⟩ := List.mem_map.mp lit
    rintro ⟨z,h⟩
    have w : e.read (Faces.plus (picture x) G)=true := by
      rw [sum_edge,t e m,← edge_read e f,y,Bool.xor_false]
    simp [Border.read,h] at w
  obtain ⟨y,g⟩ := (detected _).mpr b
  refine ⟨y,g.1,?_,?_⟩
  · unfold rendered
    apply List.map_congr_left
    intro e m
    rw [edge_read e f,edge_read e g,sum_edge,t e m,Bool.xor_false]
  intro q
  obtain ⟨z,eq⟩ := (Faces.same_iff f g).mp q
  exact u ⟨z,fun v => by have i := eq v;simpa only [Faces.plus,Bool.xor_right_inj] using i⟩

theorem short_dark (i : Single s) (j : Relays s) (u : Second d)
    (k : (execute d s).length≤4) : true∉execute d s := by
  intro v
  obtain ⟨l,y,b⟩ := route i d
  have t : l.length≤4 := by simpa [y,rendered] using k
  obtain ⟨x,a,e,h⟩ := twin u t (y ▸ v)
  have w := j d (fill x) u (by rwa [Second,saved]) (b _ (by rwa [saved]))
  rw [saved] at w
  exact h w

end Xinghan.Marked.Listen.Hear.Mean
