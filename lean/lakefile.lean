import Lake
open Lake DSL

package monomialProductCMType where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib MonomialProductCMType where
  roots := #[`MonomialProductCMType]
  globs := #[`MonomialProductCMType]
