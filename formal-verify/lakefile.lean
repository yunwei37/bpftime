import Lake
open Lake DSL

package BpftimeFormal where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib BpftimeFormal

@[default_target]

lean_exe ebpf_oracle where
  root := `Main
